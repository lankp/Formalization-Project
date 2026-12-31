/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteEtaleAtlasQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The terminal scheme in a big fppf site

## Main definitions

* `AlgebraicGeometry.Space.integersMap`: the morphism to the terminal scheme, in the site.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_terminal`: a big fppf site contains the terminal scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A big fppf site contains the terminal scheme. -/
theorem BigFppfSite.contains_terminal (B : BigFppfSite.{u}) : B.Contains (⊤_ Scheme.{u}) := by
  have htop : (⊤_ Scheme.{u}).size = Cardinal.aleph0 := by
    let e : (⊤_ Scheme.{u}) ≅ Spec (.of (ULift.{u} ℤ)) :=
      terminalIsTerminal.uniqueUpToIso specULiftZIsTerminal
    calc
      (⊤_ Scheme.{u}).size = (Spec (.of (ULift.{u} ℤ))).size := Scheme.size_congr e
      _ = max Cardinal.aleph0 (Cardinal.mk (ULift.{u} ℤ)) := Scheme.size_Spec _
      _ = Cardinal.aleph0 := by simp
  change (⊤_ Scheme.{u}).size < B.cutoff
  rw [htop]
  exact B.aleph0_lt_cutoff

/-- The morphism from `S` to the terminal scheme, in the site. -/
noncomputable abbrev Space.integersMap (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩

end AlgebraicGeometry

end
