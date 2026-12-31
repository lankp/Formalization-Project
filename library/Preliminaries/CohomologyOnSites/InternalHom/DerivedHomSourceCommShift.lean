/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomSourceCommShift.lean and
DerivedSheafHomContravariantCommShift.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Shift.Localization
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexSourceShiftCommShift

/-!
# The derived internal Hom commutes with the shift of its source

Let `(C, O)` be a ringed site and `M` an object of `D(O)`. The functor
`RSheafHom(-, M) : D(O)ᵒᵖ ⥤ D(O)` commutes with the shift. The structure descends from that of
`SheafHom(-, I)` for a K-injective resolution `I` of `M`.

## Main definitions

* `AlgebraicGeometry.RingedSite.derivedSheafHomFlipCommShift`: this structure.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 08DH](https://stacks.math.columbia.edu/tag/08DH)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor DerivedCategory Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

namespace AlgebraicGeometry.RingedSite

universe u d

variable (X : RingedSite.{u, u, u}) [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

section Complexes

variable (N : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The model of `RSheafHom(-, N)` is `SheafHom(-, I)` followed by the localization, where `I` is
the K-injective resolution of `N`. -/
def derivedSheafHomModelFlipIso :
    (sheafHomComplexBifunctor X).flip.obj ((kInjectiveResolution X).obj N) ⋙ Q ≅
      (derivedSheafHomModel X).flip.obj N :=
  Iso.refl _

/-- The model of `RSheafHom(-, N)` commutes with the shift. -/
@[instance_reducible]
def derivedSheafHomModelFlipCommShift : ((derivedSheafHomModel X).flip.obj N).CommShift ℤ :=
  Functor.CommShift.ofIso (derivedSheafHomModelFlipIso X N) ℤ

attribute [local instance] derivedSheafHomModelFlipCommShift derivedSheafHomBifunctorLifting

/-- `RSheafHom(-, N)` is the descent of its model along the localization. -/
@[instance_reducible]
def derivedSheafHomFlipLifting :
    Localization.Lifting Q.op (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).op
      ((derivedSheafHomModel X).flip.obj N) ((derivedSheafHomBifunctor X).flip.obj (Q.obj N)) :=
  Localization.Lifting₂.snd Q.op Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).op
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    (derivedSheafHomModel X) (derivedSheafHomBifunctor X) N

attribute [local instance] derivedSheafHomFlipLifting

/-- `RSheafHom(-, N)` commutes with the shift for a complex `N`. -/
@[instance_reducible]
def derivedSheafHomFlipCommShiftOfQ :
    ((derivedSheafHomBifunctor X).flip.obj (Q.obj N)).CommShift ℤ :=
  Functor.commShiftOfLocalization Q.op (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)).op ℤ
    ((derivedSheafHomModel X).flip.obj N) ((derivedSheafHomBifunctor X).flip.obj (Q.obj N))

end Complexes

/-- `RSheafHom(-, M)` commutes with the shift: `RSheafHom(K[-n], M) ≅ RSheafHom(K, M)[n]`. -/
instance derivedSheafHomFlipCommShift (M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((derivedSheafHomBifunctor X).flip.obj M).CommShift ℤ :=
  letI := derivedSheafHomFlipCommShiftOfQ X (Q.objPreimage M)
  Functor.CommShift.ofIso ((derivedSheafHomBifunctor X).flip.mapIso (Q.objObjPreimageIso M)) ℤ

end AlgebraicGeometry.RingedSite

end
