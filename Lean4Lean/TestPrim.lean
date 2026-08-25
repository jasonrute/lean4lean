
import Lean4Lean.Verify.TypeChecker
import Lean4Lean.Environment

open Lean4Lean

example (n : Name) (h : Environment.primitives.contains n = false) : True := by
  simp [Environment.primitives] at h
  trivial

