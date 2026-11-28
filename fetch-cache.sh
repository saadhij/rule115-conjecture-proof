#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake exe cache get --repo=leanprover-community/mathlib4 \
  Mathlib.Data.Fintype.Basic \
  Mathlib.Tactic.FinCases \
  Mathlib.Tactic.DeriveFintype \
  Mathlib.Dynamics.PeriodicPts.Lemmas \
  Mathlib.GroupTheory.Perm.Cycle.Basic \
  Mathlib.Data.Finset.Max \
  Mathlib.Tactic
