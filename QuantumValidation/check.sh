#!/usr/bin/env bash
set -euo pipefail

QV_SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
QV_LEAN_ROOT="$(cd -- "$QV_SCRIPT_DIR/.." && pwd)"
QV_CACHE_ROOT="$QV_LEAN_ROOT/.cache/quantum-validation"
QV_REPO_ROOT="$QV_CACHE_ROOT/repos"
QV_LOG_ROOT="$QV_CACHE_ROOT/logs"
QV_ELAN_ROOT="${QV_ELAN_ROOT:-${ELAN_HOME:-}}"
QV_XDG_CACHE="$QV_LEAN_ROOT/.cache"

if [[ -z "$QV_ELAN_ROOT" && -d "$QV_LEAN_ROOT/.elan" ]]; then
  QV_ELAN_ROOT="$QV_LEAN_ROOT/.elan"
fi

QV_LEAN_QIT_URL="https://github.com/QuAIR/Lean-QIT.git"
QV_LEAN_QIT_COMMIT="48d45151754c3f6a5c2c4a46d639526e41bd7456"
QV_LEAN_QUANTUM_URL="https://github.com/Hayata-Yamasaki-Group/lean-quantum.git"
QV_LEAN_QUANTUM_COMMIT="e8603bc958f7f1fa47d26d1b781db4cd69800679"
QV_TNLEAN_URL="https://github.com/LionSR/TNLean.git"
QV_TNLEAN_COMMIT="eb619d24829577f056e3003e94898083bafb89c3"

mkdir -p "$QV_REPO_ROOT" "$QV_LOG_ROOT"

usage() {
  printf '%s\n' \
    "Usage: QuantumValidation/check.sh [local|lean-qit|lean-quantum|tnlean|audit|all]" \
    "" \
    "Environment:" \
    "  QV_OFFLINE=1     Never clone or fetch; require cached pinned checkouts." \
    "  QV_SKIP_CACHE=1  Skip 'lake exe cache get' for external repositories." \
    "  QV_ELAN_ROOT     Optional elan home; defaults to ELAN_HOME or .elan/." \
    "  QV_LAKE_BIN      Optional explicit path to the lake executable." \
    "  QV_ELAN_BIN      Optional explicit path to the elan executable."
}

resolve_lake() {
  if [[ -n "${QV_LAKE_BIN:-}" ]]; then
    printf '%s\n' "$QV_LAKE_BIN"
  elif [[ -n "$QV_ELAN_ROOT" && -x "$QV_ELAN_ROOT/bin/lake" ]]; then
    printf '%s\n' "$QV_ELAN_ROOT/bin/lake"
  elif command -v lake >/dev/null 2>&1; then
    command -v lake
  else
    printf '%s\n' \
      "lake not found; set QV_LAKE_BIN or make lake available on PATH" >&2
    return 2
  fi
}

resolve_elan() {
  if [[ -n "${QV_ELAN_BIN:-}" ]]; then
    printf '%s\n' "$QV_ELAN_BIN"
  elif [[ -n "$QV_ELAN_ROOT" && -x "$QV_ELAN_ROOT/bin/elan" ]]; then
    printf '%s\n' "$QV_ELAN_ROOT/bin/elan"
  elif command -v elan >/dev/null 2>&1; then
    command -v elan
  else
    printf '%s\n' \
      "elan not found; set QV_ELAN_BIN or make elan available on PATH" >&2
    return 2
  fi
}

qv_lake() {
  local repo_path="$1"
  shift
  local lake_bin
  lake_bin="$(resolve_lake)"
  (
    cd "$repo_path"
    if [[ -n "$QV_ELAN_ROOT" ]]; then
      env \
        ELAN_HOME="$QV_ELAN_ROOT" \
        XDG_CACHE_HOME="$QV_XDG_CACHE" \
        "$lake_bin" "$@"
    else
      env XDG_CACHE_HOME="$QV_XDG_CACHE" "$lake_bin" "$@"
    fi
  )
}

qv_elan() {
  local elan_bin
  elan_bin="$(resolve_elan)"
  if [[ -n "$QV_ELAN_ROOT" ]]; then
    env ELAN_HOME="$QV_ELAN_ROOT" "$elan_bin" "$@"
  else
    "$elan_bin" "$@"
  fi
}

ensure_toolchain() {
  local repo_path="$1"
  local toolchain
  toolchain="$(tr -d '\r\n' < "$repo_path/lean-toolchain")"
  if ! qv_elan toolchain list | rg -Fxq "$toolchain"; then
    if [[ "${QV_OFFLINE:-0}" == "1" ]]; then
      printf 'missing toolchain in offline mode: %s\n' "$toolchain" >&2
      return 2
    fi
    qv_elan toolchain install "$toolchain"
  fi
}

ensure_repo() {
  local name="$1"
  local url="$2"
  local commit="$3"
  local repo_path="$QV_REPO_ROOT/$name"

  if [[ ! -d "$repo_path/.git" ]]; then
    if [[ "${QV_OFFLINE:-0}" == "1" ]]; then
      printf 'missing repository in offline mode: %s\n' "$repo_path" >&2
      return 2
    fi
    git clone --filter=blob:none --no-checkout "$url" "$repo_path"
  fi

  local actual_url
  actual_url="$(git -C "$repo_path" remote get-url origin)"
  if [[ "$actual_url" != "$url" ]]; then
    printf 'unexpected origin for %s: %s\n' "$name" "$actual_url" >&2
    return 2
  fi

  if ! git -C "$repo_path" cat-file -e "${commit}^{commit}" 2>/dev/null; then
    if [[ "${QV_OFFLINE:-0}" == "1" ]]; then
      printf 'missing pinned commit in offline mode: %s %s\n' "$name" "$commit" >&2
      return 2
    fi
    git -C "$repo_path" fetch --depth 1 origin "$commit"
  fi

  if [[ "$(git -C "$repo_path" rev-parse HEAD)" != "$commit" ]]; then
    git -C "$repo_path" checkout --detach "$commit"
  fi
  printf '%s\n' "$repo_path"
}

run_adapter() {
  local name="$1"
  local repo_path="$2"
  local adapter="$3"
  local log_path="$QV_LOG_ROOT/$name-axioms.log"

  if ! qv_lake "$repo_path" env lean "$adapter" >"$log_path" 2>&1; then
    cat "$log_path"
    return 2
  fi
  cat "$log_path"
  "$QV_SCRIPT_DIR/check_axiom_log.py" "$log_path"
}

prepare_external() {
  local repo_path="$1"
  if [[ "${QV_SKIP_CACHE:-0}" != "1" ]]; then
    qv_lake "$repo_path" exe cache get
  fi
}

run_local() {
  printf '%s\n' "== local proof integrity and pseudo-entropy contract =="
  "$QV_SCRIPT_DIR/audit_lean.py" \
    "$QV_LEAN_ROOT/LeanPlayground" \
    "$QV_SCRIPT_DIR/Adapters/LocalContract.lean" \
    --fail-on-findings
  qv_lake "$QV_LEAN_ROOT" build \
    LeanPlayground.QuantumValidation \
    LeanPlayground.ClosedString.Specification \
    LeanPlayground.ConeGauge.Photonic \
    LeanPlayground.ConeGauge.Examples.PhotonicImaginaryGauge \
    LeanPlayground.ConformalSigma \
    LeanPlayground.TwoTime
  run_adapter \
    "local" \
    "$QV_LEAN_ROOT" \
    "$QV_SCRIPT_DIR/Adapters/LocalContract.lean"
}

run_lean_qit() {
  printf '%s\n' "== Lean-QIT adapter =="
  local repo_path
  repo_path="$(ensure_repo lean-qit "$QV_LEAN_QIT_URL" "$QV_LEAN_QIT_COMMIT")"
  ensure_toolchain "$repo_path"
  "$QV_SCRIPT_DIR/audit_lean.py" "$repo_path/QIT" --fail-on-findings
  prepare_external "$repo_path"
  qv_lake "$repo_path" build \
    QIT.Core.Channel \
    QIT.Information.Entropy.Entropy
  run_adapter \
    "lean-qit" \
    "$repo_path" \
    "$QV_SCRIPT_DIR/Adapters/LeanQIT.lean"
}

run_lean_quantum() {
  printf '%s\n' "== Lean-Quantum adapter =="
  local repo_path
  repo_path="$(
    ensure_repo lean-quantum "$QV_LEAN_QUANTUM_URL" "$QV_LEAN_QUANTUM_COMMIT"
  )"
  ensure_toolchain "$repo_path"
  "$QV_SCRIPT_DIR/audit_lean.py" "$repo_path/Quantum" --fail-on-findings
  prepare_external "$repo_path"
  qv_lake "$repo_path" build \
    Quantum.QuantumEntropy.SandwichedRenyiNonNeg
  run_adapter \
    "lean-quantum" \
    "$repo_path" \
    "$QV_SCRIPT_DIR/Adapters/LeanQuantum.lean"
}

run_tnlean() {
  printf '%s\n' "== TNLean adapter =="
  local repo_path
  repo_path="$(ensure_repo tnlean "$QV_TNLEAN_URL" "$QV_TNLEAN_COMMIT")"
  ensure_toolchain "$repo_path"
  "$QV_SCRIPT_DIR/audit_lean.py" \
    "$repo_path/TNLean" \
    --allow-axiom hayashi_ssa_equality_characterization_forward
  prepare_external "$repo_path"
  qv_lake "$repo_path" build \
    TNLean.MPS.FundamentalTheorem.Basic \
    TNLean.Wielandt.SpanGrowth.NonzeroTraceProduct
  run_adapter \
    "tnlean" \
    "$repo_path" \
    "$QV_SCRIPT_DIR/Adapters/TNLean.lean"
}

run_audit() {
  run_local
  if [[ -d "$QV_REPO_ROOT/lean-qit/.git" ]]; then
    "$QV_SCRIPT_DIR/audit_lean.py" \
      "$QV_REPO_ROOT/lean-qit/QIT" --fail-on-findings
  fi
  if [[ -d "$QV_REPO_ROOT/lean-quantum/.git" ]]; then
    "$QV_SCRIPT_DIR/audit_lean.py" \
      "$QV_REPO_ROOT/lean-quantum/Quantum" --fail-on-findings
  fi
  if [[ -d "$QV_REPO_ROOT/tnlean/.git" ]]; then
    "$QV_SCRIPT_DIR/audit_lean.py" \
      "$QV_REPO_ROOT/tnlean/TNLean" \
      --allow-axiom hayashi_ssa_equality_characterization_forward
  fi
}

QV_MODE="${1:-local}"
case "$QV_MODE" in
  local)
    run_local
    ;;
  lean-qit)
    run_lean_qit
    ;;
  lean-quantum)
    run_lean_quantum
    ;;
  tnlean)
    run_tnlean
    ;;
  audit)
    run_audit
    ;;
  all)
    run_local
    run_lean_qit
    run_lean_quantum
    run_tnlean
    ;;
  -h|--help|help)
    usage
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac
