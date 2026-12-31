/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/PullbackOnRingedSpaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.OfSheaf
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
public import Preliminaries.CohomologyOfSheaves.KFlat.OnARingedSpace
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.KFlat.Pullback
public import Preliminaries.SheavesOfModules.StalkKFlat
import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
import Preliminaries.MoreOnAlgebra.KFlat.Iso
import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback
import Preliminaries.Tags.StacksAttribute

/-!
# Pullback preserves K-flatness

Let `f : X ⟶ Y` be a morphism of ringed spaces. The degreewise pullback of a K-flat complex of
`𝒪_Y`-modules is a K-flat complex of `𝒪_X`-modules ([Stacks, Tag 06YC]). K-flatness is read at the
stalks ([Stacks, Tag 06YB]), the stalk of the pullback at `x` is a base change of the stalk at
`f(x)` ([Stacks, Tag 0098]), and extension of scalars preserves K-flatness ([Stacks, Tag 06Y1]).

## Main definitions

* `DCAG.SheafOfModules.KFlatPullback.extendStalk`: degreewise extension of scalars along a
  homomorphism between two stalk rings.

## Main results

* `DCAG.SheafOfModules.KFlatPullback.exists_extendStalk_iso`: the stalk complex of `f^*M` at `x` is
  an extension of scalars of the stalk complex of `M` at `f(x)`.
* `DCAG.SheafOfModules.KFlatPullback.kFlat_pullback`: the pullback of a K-flat complex is K-flat.

## Implementation notes

The stalk rings are written over a sheaf of commutative rings on `Opens.grothendieckTopology T`:
instance search finds their commutativity there and not for the structure sheaf of a ringed space.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06Y1](https://stacks.math.columbia.edu/tag/06Y1)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace DCAG.SheafOfModules.KFlatPullback

section Site

variable {T : TopCat.{u}}
  (R : CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommRingCat.{u})

/-- The stalk ring at a point of `T`, as the `RingCat`-valued stalk of the underlying sheaf of rings
of `R`. -/
abbrev siteStalkRing (t : T) : Type u :=
  ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (DCAG.SheafOfModules.Tensor.ringSheaf R).obj t)

variable {T' : TopCat.{u}}
  (R' : CategoryTheory.Sheaf (Opens.grothendieckTopology T') CommRingCat.{u})

/-- Degreewise extension of scalars along a homomorphism between two stalk rings. -/
def extendStalk (t : T) (t' : T') (φ : siteStalkRing R t →+* siteStalkRing R' t') :
    CochainComplex (ModuleCat.{u} (siteStalkRing R t)) ℤ ⥤
      CochainComplex (ModuleCat.{u} (siteStalkRing R' t')) ℤ :=
  CochainComplex.extendScalarsLarge.{u, u, u} φ

/-- Extension of scalars along a homomorphism of stalk rings preserves K-flatness. -/
theorem kFlat_extendStalk (t : T) (t' : T') (φ : siteStalkRing R t →+* siteStalkRing R' t')
    (K : CochainComplex (ModuleCat.{u} (siteStalkRing R t)) ℤ)
    (hK : CochainComplex.KFlat.{u, u} K) :
    CochainComplex.KFlat.{u, u} ((extendStalk R R' t t' φ).obj K) :=
  CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{u, u, u} φ K hK

end Site

/-- K-flatness of a complex of modules over a stalk ring is invariant under isomorphism. -/
theorem kFlat_of_stalkIso {T : TopCat.{u}}
    (R : CategoryTheory.Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}) (t : T)
    {K L : CochainComplex (ModuleCat.{u} (siteStalkRing R t)) ℤ} (e : K ≅ L)
    (hK : CochainComplex.KFlat.{u, u} K) : CochainComplex.KFlat.{u, u} L :=
  CochainComplex.KFlat.of_iso (R := siteStalkRing R t) e hK

/-- For a morphism of ringed spaces `f : X ⟶ Y`, a point `x` of `X` and a complex `M` of
`𝒪_Y`-modules, the stalk complex of `f^*M` at `x` is an extension of scalars of the stalk complex of
`M` at `f(x)`. -/
theorem exists_extendStalk_iso {X Y : RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)
    (M : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ) :
    ∃ φ : siteStalkRing Y.sheaf (f.hom.base x) →+* siteStalkRing X.sheaf x,
      Nonempty (AlgebraicGeometry.SheafOfModules.stalkComplex X.sheaf x
          (((RingedSpaceModuleAdjunction.modulePullback f).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj M) ≅
        (extendStalk Y.sheaf X.sheaf (f.hom.base x) x φ).obj
          (AlgebraicGeometry.SheafOfModules.stalkComplex Y.sheaf (f.hom.base x) M)) :=
  ⟨(DCAG.RingedSpace.stalkRingMap f x).hom,
    ⟨(DCAG.RingedSpace.stalkModulePullbackComplexIso f x (ComplexShape.up ℤ)).app M⟩⟩

/-- The degreewise pullback of a K-flat complex of `𝒪_Y`-modules along a morphism of ringed spaces
`f : X ⟶ Y` is a K-flat complex of `𝒪_X`-modules. -/
@[stacks 06YC]
theorem kFlat_pullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hK : DCAG.SheafOfModules.IsKFlat Y.sheaf K) :
    DCAG.SheafOfModules.IsKFlat X.sheaf
      (((RingedSpaceModuleAdjunction.modulePullback f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) := by
  refine (KFlatStalkCriterion.kFlat_iff_stalkwise X.sheaf _).2 fun x ↦ ?_
  obtain ⟨φ, ⟨e⟩⟩ := exists_extendStalk_iso f x K
  exact kFlat_of_stalkIso X.sheaf x e.symm
    (kFlat_extendStalk Y.sheaf X.sheaf (f.hom.base x) x φ _
      ((KFlatStalkCriterion.kFlat_iff_stalkwise Y.sheaf K).1 hK (f.hom.base x)))

/-- `kFlat_pullback` for the functor `DCAG.KFlat.modulePullback` and the predicate
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`, which are the same by `rfl`. -/
theorem kFlat_modulePullback {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ)
    (hK : AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat X
      (((DCAG.KFlat.modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  kFlat_pullback f K hK

end DCAG.SheafOfModules.KFlatPullback

end

end
