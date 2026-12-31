/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Iso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules

/-!
# Restriction of modules to a smaller open subspace

Let `V ≤ U` be opens of a ringed space `X`. Restriction of `O_U`-modules to `V` is defined through
the slices of the site of opens of `X`, so that only opens of `X` occur and restriction is
transitive. Morphisms and homotopies on the slice over an open of the subspace `U` are carried to
the open subspace of `X` which corresponds to it.

## Main definitions

* `AlgebraicGeometry.RingedSpace.restrictModulesOfLE`: restriction from `U` to `V`.
* `AlgebraicGeometry.RingedSpace.restrictModulesOfLECompIso` and
  `AlgebraicGeometry.RingedSpace.restrictComplexOfLEIso`: restriction to `U` and then to `V` is
  restriction to `V`, for modules and for complexes.
* `AlgebraicGeometry.RingedSpace.restrictOverHom`,
  `AlgebraicGeometry.RingedSpace.restrictOverComplexHom` and
  `AlgebraicGeometry.RingedSpace.restrictOverHomotopy`: the passage from the slice over an open of
  `U` to an open of `X`, for morphisms of modules, morphisms of complexes and homotopies.

## Main results

* `AlgebraicGeometry.RingedSpace.isStrictlyPerfect_restrictModulesOfLE`: restriction preserves
  strictly perfect complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u

variable {X : RingedSpace.{u, u}}

/-- Restriction of `O_U`-modules to an open subspace `V ≤ U`, for `U` and `V` open in `X`. It is
read on the slices of the site of opens of `X` over `U` and `V`. -/
def restrictModulesOfLE (X : RingedSpace.{u, u}) {U V : Opens X.carrier} (h : V ≤ U) :
    OXMod.{u, u} (X.restrict U.isOpenEmbedding) ⥤
      OXMod.{u, u} (X.restrict V.isOpenEmbedding) :=
  (U.sheafOfModulesEquivOver (structureSheafOfRings X)).inverse ⋙
    SheafOfModules.overMap (structureSheafOfRings X) (homOfLE h) ⋙
      (V.sheafOfModulesEquivOver (structureSheafOfRings X)).functor

/-- Restriction to a smaller open subspace is additive. -/
instance restrictModulesOfLE_additive (X : RingedSpace.{u, u}) {U V : Opens X.carrier}
    (h : V ≤ U) : (restrictModulesOfLE X h).Additive where
  map_add := by intros; ext _ _; rfl

/-- Restriction of modules from the slice over `U` to the slice over `V ≤ U` preserves finite
limits. -/
theorem overMap_preservesFiniteLimits (X : RingedSpace.{u, u}) {U V : Opens X.carrier}
    (h : V ≤ U) :
    PreservesFiniteLimits
      (SheafOfModules.overMap.{u} (structureSheafOfRings X) (homOfLE h)) := by
  refine ⟨fun J _ _ ↦ ⟨fun {K} ↦ ⟨fun {c} hc ↦ ?_⟩⟩⟩
  refine ⟨isLimitOfReflects (SheafOfModules.forget ((structureSheafOfRings X).over V))
    (PresheafOfModules.evaluationJointlyReflectsLimits _ _ fun W ↦ ?_)⟩
  exact isLimitOfPreserves
    (SheafOfModules.evaluation ((structureSheafOfRings X).over U)
      (Opposite.op ((Over.map (homOfLE h)).obj W.unop))) hc

/-- Restriction to a smaller open subspace preserves finite limits. -/
instance restrictModulesOfLE_preservesFiniteLimits (X : RingedSpace.{u, u})
    {U V : Opens X.carrier} (h : V ≤ U) :
    PreservesFiniteLimits (restrictModulesOfLE.{u} X h) := by
  have := overMap_preservesFiniteLimits X h
  exact inferInstanceAs (PreservesFiniteLimits
    ((U.sheafOfModulesEquivOver.{u} (structureSheafOfRings X)).inverse ⋙
      SheafOfModules.overMap.{u} (structureSheafOfRings X) (homOfLE h) ⋙
      (V.sheafOfModulesEquivOver.{u} (structureSheafOfRings X)).functor))

/-- Restriction to a smaller open subspace preserves finite colimits. -/
instance restrictModulesOfLE_preservesFiniteColimits (X : RingedSpace.{u, u})
    {U V : Opens X.carrier} (h : V ≤ U) :
    PreservesFiniteColimits (restrictModulesOfLE.{u} X h) :=
  inferInstanceAs (PreservesFiniteColimits
    ((U.sheafOfModulesEquivOver.{u} (structureSheafOfRings X)).inverse ⋙
      SheafOfModules.overMap.{u} (structureSheafOfRings X) (homOfLE h) ⋙
      (V.sheafOfModulesEquivOver.{u} (structureSheafOfRings X)).functor))

/-- Restriction from `X` to `U` and then to `V ≤ U` is restriction to `V`. -/
def restrictModulesOfLECompIso (X : RingedSpace.{u, u}) {U V : Opens X.carrier}
    (h : V ≤ U) : restrictModules X U ⋙ restrictModulesOfLE X h ≅ restrictModules X V := by
  let R := structureSheafOfRings X
  let EU := U.sheafOfModulesEquivOver.{u} R
  let EV := V.sheafOfModulesEquivOver.{u} R
  let F := SheafOfModules.overMap.{u} R (homOfLE h)
  exact Functor.isoWhiskerRight (restrictModulesIsoOverComp X U).symm (EU.inverse ⋙ F ⋙ EV.functor)
    ≪≫ Functor.associator (SheafOfModules.overFunctor.{u} R U) EU.functor _
    ≪≫ Functor.isoWhiskerLeft _ (Functor.associator EU.functor EU.inverse (F ⋙ EV.functor)).symm
    ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight EU.unitIso.symm (F ⋙ EV.functor))
    ≪≫ (Functor.associator (SheafOfModules.overFunctor.{u} R U) F EV.functor).symm
    ≪≫ Functor.isoWhiskerRight (SheafOfModules.overFunctorMap.{u} R (homOfLE h)) EV.functor
    ≪≫ restrictModulesIsoOverComp X V

/-- Restriction of a complex from `X` to `U` and then to `V ≤ U` is its restriction to `V`. -/
def restrictComplexOfLEIso (X : RingedSpace.{u, u}) {U V : Opens X.carrier} (h : V ≤ U)
    (A : CochainComplex (OXMod.{u, u} X) ℤ) :
    ((restrictModulesOfLE X h).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictComplex A U) ≅ restrictComplex A V :=
  (Functor.mapHomologicalComplexCompIso
    (restrictModulesOfLECompIso X h) (ComplexShape.up ℤ)).app A

/-- Restriction to a smaller open subspace takes `O_U` to `O_V`. -/
def restrictModulesOfLEUnitIso (X : RingedSpace.{u, u}) {U V : Opens X.carrier}
    (h : V ≤ U) :
    (restrictModulesOfLE X h).obj (structureModule (X.restrict U.isOpenEmbedding)) ≅
      structureModule (X.restrict V.isOpenEmbedding) :=
  let R := structureSheafOfRings X
  let EU := U.sheafOfModulesEquivOver.{u} R
  let EV := V.sheafOfModulesEquivOver.{u} R
  EV.functor.mapIso
      ((SheafOfModules.overMap.{u} R (homOfLE h)).mapIso
        (EU.inverse.mapIso (U.sheafOfModulesEquivOverUnit R).symm ≪≫
          (EU.unitIso.app (SheafOfModules.unit (R.over U))).symm) ≪≫
        SheafOfModules.overMapUnitIso (R := R) (homOfLE h)) ≪≫
    V.sheafOfModulesEquivOverUnit R

/-- Restriction to a smaller open subspace preserves direct summands of finite free modules. -/
theorem isDirectSummandOfFiniteFree_restrictModulesOfLE {U V : Opens X.carrier}
    (h : V ≤ U) {A : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (hA : IsDirectSummandOfFiniteFree A) :
    IsDirectSummandOfFiniteFree ((restrictModulesOfLE X h).obj A) :=
  isDirectSummandOfFiniteFree_map (restrictModulesOfLE X h) (restrictModulesOfLEUnitIso X h) hA

/-- Restriction to a smaller open subspace preserves strictly perfect complexes. -/
theorem isStrictlyPerfect_restrictModulesOfLE {U V : Opens X.carrier} (h : V ≤ U)
    {P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (hP : IsStrictlyPerfect P) :
    IsStrictlyPerfect (((restrictModulesOfLE X h).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj P) :=
  isStrictlyPerfect_map (restrictModulesOfLE X h) (restrictModulesOfLEUnitIso X h) hP

/-! ### From the slice over an open of `U` to an open of `X` -/

/-- For opens `W ≤ U` of `X` and an open `V` of `U` containing `W`: the functor taking an open of
`W` to its image in `U`, an object of the slice over `V`. -/
def localOverFunctor (U W : Opens X.carrier) (hWU : W ≤ U)
    (V : Opens (X.restrict U.isOpenEmbedding).carrier) (hWV : ∀ p : U, p.1 ∈ W → p ∈ V) :
    Opens W ⥤ Over V where
  obj Z := Over.mk (homOfLE (show
      U.overEquivalence.functor.obj
        (Over.mk (homOfLE (le_trans (leOfHom (W.overEquivalence.inverse.obj Z).hom) hWU))) ≤ V from
      fun p hp ↦ hWV p ((leOfHom (W.overEquivalence.inverse.obj Z).hom) hp)))
  map f := Over.homMk (U.overEquivalence.functor.map
    (Over.homMk ((W.overEquivalence.inverse.map f).left)))

variable {U W : Opens X.carrier}

/-- A morphism of `O_U`-modules on the slice over `V`, for an open `V` of `U` containing `W`, as a
morphism on the open subspace `W`. -/
def restrictOverHom (hWU : W ≤ U) (V : Opens (X.restrict U.isOpenEmbedding).carrier)
    (hWV : ∀ p : U, p.1 ∈ W → p ∈ V)
    {P Q : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (f : (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj P ⟶
      (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj Q) :
    (restrictModulesOfLE X hWU).obj P ⟶ (restrictModulesOfLE X hWU).obj Q where
  val :=
    { app := fun Z ↦ by
        letI : Module ↑((W.sheafRestrict.obj (structureSheafOfRings X)).obj.obj Z)
            ↑(((restrictModulesOfLE X hWU).obj P).val.obj Z) := ModuleCat.isModule _
        letI : Module ↑((W.sheafRestrict.obj (structureSheafOfRings X)).obj.obj Z)
            ↑(((restrictModulesOfLE X hWU).obj Q).val.obj Z) := ModuleCat.isModule _
        exact ModuleCat.ofHom
          (X := ↑(((restrictModulesOfLE X hWU).obj P).val.obj Z))
          (Y := ↑(((restrictModulesOfLE X hWU).obj Q).val.obj Z))
          { toFun := fun x ↦ f.val.app ((localOverFunctor U W hWU V hWV).op.obj Z) x
            map_add' := (f.val.app ((localOverFunctor U W hWU V hWV).op.obj Z)).hom.map_add'
            map_smul' := by
              intro r x
              exact (f.val.app ((localOverFunctor U W hWU V hWV).op.obj Z)).hom.map_smul' _ x }
      naturality := by
        intro Z Z' g
        ext x
        exact congrArg (fun k ↦ k x)
          (f.val.naturality ((localOverFunctor U W hWU V hWV).op.map g)) }

variable (hWU : W ≤ U) (V : Opens (X.restrict U.isOpenEmbedding).carrier)
  (hWV : ∀ p : U, p.1 ∈ W → p ∈ V)

/-- The passage to the open subspace `W` is compatible with composition. -/
theorem restrictOverHom_comp {P Q R : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (a : (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj P ⟶
      (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj Q)
    (b : (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj Q ⟶
      (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj R) :
    restrictOverHom hWU V hWV (a ≫ b) =
      restrictOverHom hWU V hWV a ≫ restrictOverHom hWU V hWV b := by
  ext Z x
  rfl

/-- On the restriction to the slice of a morphism of `O_U`-modules, the passage to the open subspace
`W` is restriction to `W`. -/
theorem restrictOverHom_map {P Q : OXMod.{u, u} (X.restrict U.isOpenEmbedding)}
    (g : P ⟶ Q) :
    restrictOverHom hWU V hWV ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).map g) =
      (restrictModulesOfLE X hWU).map g := by
  ext Z x
  rfl

/-- The passage to the open subspace `W` takes zero to zero. -/
theorem restrictOverHom_zero {P Q : OXMod.{u, u} (X.restrict U.isOpenEmbedding)} :
    restrictOverHom hWU V hWV (0 : (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj P ⟶
      (SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).obj Q) = 0 := by
  ext Z x
  rfl

variable {P Q : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}

/-- A morphism of complexes of `O_U`-modules on the slice over `V` as a morphism of complexes on the
open subspace `W`. -/
def restrictOverComplexHom
    (f : ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ⟶
      ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) :
    ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ⟶
      ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q where
  f i := restrictOverHom hWU V hWV (f.f i)
  comm' i j hij := by
    refine (congrArg (restrictOverHom hWU V hWV (P := P.X i) (Q := Q.X j)) (f.comm i j)).trans ?_
    ext Z x
    rfl

/-- The components of `AlgebraicGeometry.RingedSpace.restrictOverComplexHom`. -/
@[simp]
theorem restrictOverComplexHom_f
    (f : ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ⟶
      ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) (i : ℤ) :
    (restrictOverComplexHom hWU V hWV f).f i = restrictOverHom hWU V hWV (f.f i) := rfl

/-- The passage to `W` of morphisms of complexes is compatible with composition. -/
theorem restrictOverComplexHom_comp
    {R : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (a : ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ⟶
      ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q)
    (b : ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q ⟶
      ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj R) :
    restrictOverComplexHom hWU V hWV (a ≫ b) =
      restrictOverComplexHom hWU V hWV a ≫ restrictOverComplexHom hWU V hWV b :=
  HomologicalComplex.hom_ext _ _ fun i ↦ restrictOverHom_comp hWU V hWV (a.f i) (b.f i)

/-- On the restriction to the slice of a morphism of complexes, the passage to `W` is restriction to
`W`. -/
theorem restrictOverComplexHom_map (g : P ⟶ Q) :
    restrictOverComplexHom hWU V hWV (((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding))
          V).mapHomologicalComplex (ComplexShape.up ℤ)).map g) =
      ((restrictModulesOfLE X hWU).mapHomologicalComplex (ComplexShape.up ℤ)).map g :=
  HomologicalComplex.hom_ext _ _ fun i ↦ restrictOverHom_map hWU V hWV (g.f i)

/-- A homotopy on the slice over `V` as a homotopy on the open subspace `W`. -/
def restrictOverHomotopy
    {f g : ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P ⟶
      ((SheafOfModules.overFunctor
        (structureSheafOfRings (X.restrict U.isOpenEmbedding)) V).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q}
    (H : Homotopy f g) :
    Homotopy (restrictOverComplexHom hWU V hWV f) (restrictOverComplexHom hWU V hWV g) where
  hom i j := restrictOverHom hWU V hWV (H.hom i j)
  zero i j hij := by rw [H.zero i j hij, restrictOverHom_zero]
  comm i := by
    refine (congrArg (restrictOverHom hWU V hWV (P := P.X i) (Q := Q.X i)) (H.comm i)).trans ?_
    ext Z x
    rfl

end AlgebraicGeometry.RingedSpace

end
