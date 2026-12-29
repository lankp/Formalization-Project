/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/CoherentAdicPro.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Indization.Category
public import SchemeTheory.Schemes.Duality.ExtensionZeroCoherent.SheafSubmodule
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice

/-!
# Coherent adic systems as pro-objects

Let `X` be a scheme and `I` a quasi-coherent ideal sheaf on `X`. A coherent adic system along
`I` is in particular an inverse system of quasi-coherent modules, hence determines a
pro-object of the category of quasi-coherent modules on `X`. This file proves that the
resulting functor `Coh(X, I) ⥤ Pro(QCoh(X))` is fully faithful: a coherent adic system is
determined, together with all of its morphisms, by the pro-object it presents.

Fullness is where the adic conditions enter. A morphism of pro-objects is represented at each
stage `n` by a map `F_m ⟶ G_n` out of some stage `m`; since `G_n` is annihilated by
`I ^ (n+1)` and the transitions of `F` are the quotient maps by the powers of `I`, such a map
factors through `F_n`, and the surjectivity of the transitions of `F` makes the resulting
family compatible. Faithfulness follows from the transitions of `F` being monomorphisms after
passage to the pro-category.

## Main definitions

* `AlgebraicGeometry.Scheme.QuasicoherentModules` — the category `QCoh(X)` of quasi-coherent
  modules on a scheme.

## Implementation notes

Pro-objects are realized as the opposite of Mathlib's ind-category of the opposite category,
`(Ind (QCoh(X))ᵒᵖ)ᵒᵖ`. Mathlib's `Ind` requires a small filtered index category in the
category's hom universe, so the index `ℕᵒᵖᵒᵖ` is transported along
`Shrink.equivalence` and `ShrinkHoms.equivalence`; the private `adic*` declarations below
carry that bookkeeping. The source's positive indexing is shifted to the zero-indexed inverse
sequences of `CoherentAdicSystems`, so the object at `n` is the source's
`F_{n+1}`. The Noetherian hypothesis of the source is not needed for full faithfulness: the
proof uses only the quotient transitions and the ideal-power annihilation.

## References

* [Stacks Project, Tag 0EIQ](https://stacks.math.columbia.edu/tag/0EIQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u vC uC

namespace AlgebraicGeometry.Scheme

/-- The category `QCoh(X)` of quasi-coherent modules on a scheme, as the full subcategory of
`X.Modules` on the quasi-coherent objects. -/
public abbrev QuasicoherentModules (X : Scheme.{u}) :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory

end AlgebraicGeometry.Scheme

namespace DCAG.Coherent

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

lemma idealPowerMultiple_le_comap {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)
    {M N : X.Modules} (f : M ⟶ N) (Q : N.Submodule)
    (hq : DCAG.Algebraization.idealPowerMultiple I n N ≤ Q) :
    DCAG.Algebraization.idealPowerMultiple I n M ≤
      _root_.AlgebraicGeometry.sheafSubmoduleComap f Q := by
  apply (DCAG.Algebraization.idealPowerMultiple_le_iff I n M _).2
  intro U
  let J := I.ideal U ^ n
  let fU : Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) :=
    ModuleCat.Hom.hom (f.val.app (op U.1))
  have hqU : J • (⊤ : Submodule Γ(X, U) Γ(N, U)) ≤ Q.toSubmodule.obj (op U.1) :=
    (DCAG.Algebraization.idealPowerMultiple_le_iff I n N Q).mp hq U
  have hgen : J • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
      (Q.toSubmodule.obj (op U.1)).comap fU := by
    calc
      J • (⊤ : Submodule Γ(X, U) Γ(M, U)) =
          J • ((⊤ : Submodule Γ(X, U) Γ(N, U)).comap fU) := by simp
      _ ≤ (J • (⊤ : Submodule Γ(X, U) Γ(N, U))).comap fU :=
        Submodule.smul_comap_le_comap_smul fU _ _
      _ ≤ (Q.toSubmodule.obj (op U.1)).comap fU := Submodule.comap_mono hqU
  change I.ideal U ^ n • (⊤ : Submodule Γ(X, U) Γ(M, U)) ≤
    (Q.toSubmodule.obj (op U.1)).comap fU
  simpa [J] using hgen

end DCAG.Coherent

end
