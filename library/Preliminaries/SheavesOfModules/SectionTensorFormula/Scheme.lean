/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionTensorFormula/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.SheavesOfModules.SectionTensorFormula.Basic
public import Preliminaries.ModulesOnSites.Presheaf.RingPresheaf
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme

/-!
# The monoidal product of `X.Modules` on sections

## Main definitions

* `DCAG.SectionTensorFormula.tensorSectionLinear`: the monoidal product of `X.Modules` on sections.
* `DCAG.SectionTensorFormula.tensorSection`: the product of two sections, i.e.

## Main results

* `DCAG.SectionTensorFormula.tensorSectionLinear_tmul`: the map `tensorSectionLinear F G U` sends `m
  ⊗ₜ n` to `tensorSection F G m n`.
* `DCAG.SectionTensorFormula.tensorSection_add_left`: the product of sections is additive in the
  first factor.
* `DCAG.SectionTensorFormula.tensorSection_smul_left`: the product of sections is `Γ(X, U)`-linear
  in the first factor.
* `DCAG.SectionTensorFormula.tensorSection_smul_right`: the product of sections is `Γ(X, U)`-linear
  in the second factor.
* `DCAG.SectionTensorFormula.map_tensorSection`: restriction compatibility.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open TopologicalSpace Opposite DCAG.SheafOfModules.TensorSheafification

universe u

namespace DCAG.SectionTensorFormula

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory

variable {X : Scheme.{u}}

/-! ### The comparison -/

/-- The monoidal product of `X.Modules` on sections. -/
def tensorSectionLinear (F G : X.Modules) (U : X.Opens) :
    TensorProduct Γ(X, U) Γ(F, U) Γ(G, U) →ₗ[Γ(X, U)] Γ(F ⊗ G, U) :=
  ((toTensorSection X.presheaf (Scheme.ringCatIsSheaf X) F G).app (op U)).hom

/-- The product of two sections, i.e. the formula for where a pure tensor goes: the image of `m ⊗ₜ
n` under `tensorSectionLinear`. -/
def tensorSection (F G : X.Modules) {U : X.Opens} (m : Γ(F, U)) (n : Γ(G, U)) : Γ(F ⊗ G, U) :=
  tensorSectionLinear F G U (m ⊗ₜ[Γ(X, U)] n)

variable (F G : X.Modules) {U : X.Opens}

/-- The map `tensorSectionLinear F G U` sends `m ⊗ₜ n` to `tensorSection F G m n`. -/
@[simp]
lemma tensorSectionLinear_tmul (m : Γ(F, U)) (n : Γ(G, U)) :
    tensorSectionLinear F G U (m ⊗ₜ[Γ(X, U)] n) = tensorSection F G m n :=
  rfl

/-! ### Bilinearity -/

/-- The product of sections is additive in the first factor. -/
lemma tensorSection_add_left (m m' : Γ(F, U)) (n : Γ(G, U)) :
    tensorSection F G (m + m') n = tensorSection F G m n + tensorSection F G m' n :=
  (congrArg (tensorSectionLinear F G U) (TensorProduct.add_tmul m m' n)).trans (map_add _ _ _)

/-- The product of sections is `Γ(X, U)`-linear in the first factor. -/
lemma tensorSection_smul_left (r : Γ(X, U)) (m : Γ(F, U)) (n : Γ(G, U)) :
    tensorSection F G (r • m) n = r • tensorSection F G m n :=
  (congrArg (tensorSectionLinear F G U) (TensorProduct.smul_tmul' r m n).symm).trans
    (map_smul _ _ _)

/-- The product of sections is `Γ(X, U)`-linear in the second factor. -/
lemma tensorSection_smul_right (r : Γ(X, U)) (m : Γ(F, U)) (n : Γ(G, U)) :
    tensorSection F G m (r • n) = r • tensorSection F G m n :=
  (congrArg (tensorSectionLinear F G U) (TensorProduct.tmul_smul r m n)).trans (map_smul _ _ _)

/-! ### Restriction and germs -/

/-- Restriction compatibility. -/
lemma map_tensorSection {V : X.Opens} (i : V ⟶ U) (m : Γ(F, U)) (n : Γ(G, U)) :
    (F ⊗ G).presheaf.map i.op (tensorSection F G m n) =
      tensorSection F G (F.presheaf.map i.op m) (G.presheaf.map i.op n) :=
  (PresheafOfModules.naturality_apply
    (toTensorSection X.presheaf (Scheme.ringCatIsSheaf X) F G) i.op (m ⊗ₜ[Γ(X, U)] n)).symm

end DCAG.SectionTensorFormula

end
