/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecQcohEquivalence/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Equivalence

/-!
# Quasi-coherent modules on a relative spectrum

Let `𝒜` be a quasi-coherent `𝒪_S`-algebra with relative spectrum `π : Spec_S 𝒜 ⟶ S`. The direct
image along `π` is an equivalence from quasi-coherent modules on `Spec_S 𝒜` to quasi-coherent
`𝒜`-modules.

## Main definitions

* `DCAG.AlgebraicGeometry.QcohOverAlgebra.qcohRestrictScalarsEquivalence`: an isomorphism of
  quasi-coherent algebras gives an equivalence of the categories of quasi-coherent modules.
* `DCAG.AffineAlgebraEquivalence.pushforwardRingIso`: the isomorphism `π_* 𝒪 ≅ 𝒜`.
* `DCAG.AffineAlgebraEquivalence.relativeSpecQcohEquivalence`: the equivalence.

## Main results

* `DCAG.AlgebraicGeometry.QcohOverAlgebra.isQuasicoherent_restrictScalars_hom_iff`,
  `DCAG.AlgebraicGeometry.QcohOverAlgebra.isQuasicoherent_restrictScalars_inv_iff`: restriction of
  scalars along an isomorphism of quasi-coherent algebras preserves and reflects quasi-coherence.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 0H88](https://stacks.math.columbia.edu/tag/0H88)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry

universe u

noncomputable section

namespace DCAG.AlgebraicGeometry.QcohOverAlgebra

variable {S : Scheme.{u}}
  {R R' : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
  {α : S.ringCatSheaf ⟶ R} {α' : S.ringCatSheaf ⟶ R'}

/-- Let `e : R ≅ R'` be an isomorphism of quasi-coherent `𝒪_S`-algebras. An `R'`-module is
quasi-coherent if and only if it is quasi-coherent over `R`. -/
theorem isQuasicoherent_restrictScalars_hom_iff (e : R ≅ R') (he : α ≫ e.hom = α')
    (hR : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit R)).IsQuasicoherent)
    (hR' : ((SheafOfModules.restrictScalars.{u} α').obj (SheafOfModules.unit R')).IsQuasicoherent)
    (M : SheafOfModules.{u} R') :
    ((SheafOfModules.restrictScalars.{u} e.hom).obj M).IsQuasicoherent ↔ M.IsQuasicoherent := by
  subst he
  exact (QcohLimits.isQuasicoherent_restrictScalars_iff α hR
      ((SheafOfModules.restrictScalars.{u} e.hom).obj M)).symm.trans
    (QcohLimits.isQuasicoherent_restrictScalars_iff (α ≫ e.hom) hR' M)

/-- Let `e : R ≅ R'` be an isomorphism of quasi-coherent `𝒪_S`-algebras. An `R`-module is
quasi-coherent if and only if it is quasi-coherent over `R'`. -/
theorem isQuasicoherent_restrictScalars_inv_iff (e : R ≅ R') (he : α ≫ e.hom = α')
    (hR : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit R)).IsQuasicoherent)
    (hR' : ((SheafOfModules.restrictScalars.{u} α').obj (SheafOfModules.unit R')).IsQuasicoherent)
    (M : SheafOfModules.{u} R) :
    ((SheafOfModules.restrictScalars.{u} e.inv).obj M).IsQuasicoherent ↔ M.IsQuasicoherent :=
  isQuasicoherent_restrictScalars_hom_iff e.symm (e.comp_inv_eq.mpr he.symm) hR' hR M

/-- Let `e : R ≅ R'` be an isomorphism of quasi-coherent `𝒪_S`-algebras. The `R`-modules that are
quasi-coherent over `R'` are the quasi-coherent `R`-modules. -/
theorem isQuasicoherent_inverseImage_restrictScalars_inv (e : R ≅ R') (he : α ≫ e.hom = α')
    (hR : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit R)).IsQuasicoherent)
    (hR' : ((SheafOfModules.restrictScalars.{u} α').obj (SheafOfModules.unit R')).IsQuasicoherent) :
    (SheafOfModules.isQuasicoherent R').inverseImage
        (SheafOfModules.restrictScalars.{u} e.inv) = SheafOfModules.isQuasicoherent R :=
  funext fun M ↦ propext (isQuasicoherent_restrictScalars_inv_iff e he hR hR' M)

/-- The equivalence between quasi-coherent `R`-modules and quasi-coherent `R'`-modules of an
isomorphism `R ≅ R'` of quasi-coherent `𝒪_S`-algebras. -/
def qcohRestrictScalarsEquivalence (e : R ≅ R') (he : α ≫ e.hom = α')
    (hR : ((SheafOfModules.restrictScalars.{u} α).obj (SheafOfModules.unit R)).IsQuasicoherent)
    (hR' : ((SheafOfModules.restrictScalars.{u} α').obj (SheafOfModules.unit R')).IsQuasicoherent) :
    (SheafOfModules.isQuasicoherent R).FullSubcategory ≌
      (SheafOfModules.isQuasicoherent R').FullSubcategory :=
  (DCAG.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso e).congrFullSubcategory
    (isQuasicoherent_inverseImage_restrictScalars_inv e he hR hR')

end DCAG.AlgebraicGeometry.QcohOverAlgebra

namespace DCAG.AffineAlgebraEquivalence

open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.AlgebraicGeometry.AffineQcohPushforward

variable {S : Scheme.{u}} (A : DCAG.RelativeSpec.AlgebraSheaf S)
  [DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A]

/-- The isomorphism of sheaves of rings `π_* 𝒪 ≅ 𝒜` for the relative spectrum `π : Spec_S 𝒜 ⟶ S`. -/
def pushforwardRingIso :
    pushforwardRing (relativeSpecToBase A).base (relativeSpec A).ringCatSheaf ≅
      DCAG.RelativeSpec.AlgebraSheaf.ringSheaf A :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).mapIso
    ((Under.forget S.sheaf).mapIso (pushforwardAlgebraIso A))

/-- The isomorphism `π_* 𝒪 ≅ 𝒜` commutes with the morphisms from `𝒪_S`. -/
theorem structureMap_comp_pushforwardRingIso :
    (relativeSpecToBase A).toRingCatSheafHom ≫ (pushforwardRingIso A).hom =
      DCAG.RelativeSpec.AlgebraSheaf.structureMap A :=
  Sheaf.hom_ext <| NatTrans.ext <| funext fun U ↦ congrArg
    (fun φ : S.sheaf ⟶ A.right ↦ (forget₂ CommRingCat RingCat.{u}).map (φ.hom.app U))
    (Under.w (pushforwardAlgebraIso A).hom)

/-- The equivalence between quasi-coherent `π_* 𝒪`-modules and quasi-coherent `𝒜`-modules. -/
def qcohPushforwardRingEquivalence :
    (SheafOfModules.isQuasicoherent
        (pushforwardRing (relativeSpecToBase A).base
          (relativeSpec A).ringCatSheaf)).FullSubcategory ≌
      (SheafOfModules.isQuasicoherent
        (DCAG.RelativeSpec.AlgebraSheaf.ringSheaf A)).FullSubcategory :=
  DCAG.AlgebraicGeometry.QcohOverAlgebra.qcohRestrictScalarsEquivalence
    (pushforwardRingIso A) (structureMap_comp_pushforwardRingIso A)
    (isQuasicoherent_restrictScalars_pushforwardRing (relativeSpecToBase A))
    ‹DCAG.RelativeSpec.AlgebraSheaf.IsQuasicoherent A›

/-- For the relative spectrum `π : Spec_S 𝒜 ⟶ S` of a quasi-coherent algebra, the direct image is an
equivalence from quasi-coherent modules on `Spec_S 𝒜` to quasi-coherent `𝒜`-modules. -/
def relativeSpecQcohEquivalence :
    (SheafOfModules.isQuasicoherent (relativeSpec A).ringCatSheaf).FullSubcategory ≌
      (SheafOfModules.isQuasicoherent
        (DCAG.RelativeSpec.AlgebraSheaf.ringSheaf A)).FullSubcategory :=
  have := DCAG.AlgebraicGeometry.AffineQcohUnit.isEquivalence_affineQuasicoherentPushforward
    (relativeSpecToBase A)
  (affineQuasicoherentPushforward (relativeSpecToBase A)).asEquivalence.trans
    (qcohPushforwardRingEquivalence A)

end DCAG.AffineAlgebraEquivalence

end
