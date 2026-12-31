/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/StalkModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The stalks of the pullback of a sheaf of modules

Let `f : X ⟶ Y` be a morphism of ringed spaces and `x` a point of `X`.

## Main definitions

* `DCAG.RingedSpace.stalkRingMap`: the map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`.
* `DCAG.RingedSpace.stalkBaseChange`: the functor `N ↦ 𝒪_{X,x} ⊗ N` for this map.
* `DCAG.RingedSpace.stalkModulePullbackIso`: `(f^* A)_x ≅ 𝒪_{X,x} ⊗ A_{f(x)}`.
* `DCAG.RingedSpace.pushforwardSkyscraperObjIso`: the pushforward of a skyscraper sheaf is a
  skyscraper sheaf.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

noncomputable section

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction AlgebraicGeometry.SheafOfModules

section StalkRingMap

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` given by `f`. -/
def stalkRingMap :
    TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y.carrier)
        (structureSheafRing Y).obj (f.hom.base x) ⟶
      TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X.carrier) (structureSheafRing X).obj x :=
  (TopCat.Presheaf.stalkFunctor RingCat.{u} (f.hom.base x)).map (structureSheafHom f).hom ≫
    TopCat.Presheaf.stalkPushforward RingCat.{u} f.hom.base (structureSheafRing X).obj x

/-- The map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` carries the germ of `r` to the germ of `f^♯(r)`. -/
theorem stalkRingMap_germ (V : Opens Y.carrier) (hV : f.hom.base x ∈ V)
    (r : (structureSheafRing Y).obj.obj (op V)) :
    (stalkRingMap f x).hom
        ((TopCat.Presheaf.germ (C := RingCat.{u}) (X := Y.carrier)
          (structureSheafRing Y).obj V (f.hom.base x) hV).hom r) =
      (TopCat.Presheaf.germ (C := RingCat.{u}) (X := X.carrier)
          (structureSheafRing X).obj ((opensMap f).obj V) x hV).hom
        ((structureSheafHom f).hom.app (op V) r) := by
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := RingCat.{u}) V (f.hom.base x) hV
    (structureSheafHom f).hom r
  have h2 := TopCat.Presheaf.stalkPushforward_germ_apply RingCat.{u} f.hom.base
    (structureSheafRing X).obj V x hV ((structureSheafHom f).hom.app (op V) r)
  exact (congrArg (TopCat.Presheaf.stalkPushforward RingCat.{u} f.hom.base
    (structureSheafRing X).obj x).hom h1).trans h2

end StalkRingMap

section StalkCommRing

variable {X : TopCat.{u}} (R : TopCat.Presheaf CommRingCat.{u} X) (x : X)

/-- The stalks of a presheaf of commutative rings, taken as a presheaf of rings, are commutative. -/
theorem stalk_mul_comm
    (a b : ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X)
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) : a * b = b * a :=
  (SemilinearStalk.commStalkRingEquiv R x).injective <| by rw [map_mul, map_mul, mul_comm]

/-- The stalk of a presheaf of commutative rings, taken as a presheaf of rings, as a commutative
ring. -/
@[instance_reducible]
def stalkCommRing :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X)
      (R ⋙ forget₂ CommRingCat.{u} RingCat.{u}) x)) :=
  { (inferInstance : Ring _) with mul_comm := stalk_mul_comm R x }

end StalkCommRing

section PushforwardSkyscraper

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

attribute [local instance] AlgebraicGeometry.SheafOfModules.skyscraperModule

/-- The pushforward by `f` of the skyscraper sheaf at `x` with value `N` is the skyscraper sheaf at
`f(x)` with value `N`. -/
def pushforwardSkyscraperObjIso
    (N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X.carrier)
      (structureSheafRing X).obj x)) :
    (modulePushforward f).obj (skyscraperObj (structureSheafRing X) x N) ≅
      skyscraperObj (structureSheafRing Y) (f.hom.base x)
        ((ModuleCat.restrictScalars.{u, u, u} (stalkRingMap f x).hom).obj N) where
  hom := ⟨PresheafOfModules.homMk (𝟙 _) (fun V r m ↦ funext fun h ↦
    congrArg (fun t ↦ t • m h) (stalkRingMap_germ f x V.unop h.down r).symm)⟩
  inv := ⟨PresheafOfModules.homMk (𝟙 _) (fun V r m ↦ funext fun h ↦
    congrArg (fun t ↦ t • m h) (stalkRingMap_germ f x V.unop h.down r))⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The pushforward of skyscraper sheaves at `x` is the skyscraper sheaf at `f(x)`, as an
isomorphism of functors. -/
def pushforwardSkyscraperIso :
    skyscraperFunctor (structureSheafRing X) x ⋙ modulePushforward f ≅
      ModuleCat.restrictScalars.{u, u, u} (stalkRingMap f x).hom ⋙
        skyscraperFunctor (structureSheafRing Y) (f.hom.base x) :=
  NatIso.ofComponents (fun N ↦ pushforwardSkyscraperObjIso f x N) (fun _ ↦ by ext; rfl)

end PushforwardSkyscraper

section Main

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The stalk of the structure sheaf, taken as a sheaf of rings, as a commutative ring. -/
@[instance_reducible]
def structureStalkCommRing (Z : AlgebraicGeometry.RingedSpace.{u, u}) (z : Z.carrier) :
    CommRing (ToType (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Z.carrier)
      (structureSheafRing Z).obj z)) :=
  stalkCommRing Z.presheaf z

/-- The functor `N ↦ 𝒪_{X,x} ⊗ N` from modules over `𝒪_{Y,f(x)}` to modules over `𝒪_{X,x}`. -/
def stalkBaseChange :
    ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := Y.carrier)
        (structureSheafRing Y).obj (f.hom.base x)) ⥤
      ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) (X := X.carrier)
        (structureSheafRing X).obj x) :=
  letI := structureStalkCommRing Y (f.hom.base x)
  letI := structureStalkCommRing X x
  ModuleCat.extendScalars.{u, u, u} (stalkRingMap f x).hom

/-- The functor `A ↦ (f^* A)_x` is left adjoint to the pushforward of skyscraper sheaves at `x`. -/
def stalkPullbackAdjunction :
    modulePullback f ⋙ stalkFunctor (structureSheafRing X) x ⊣
      skyscraperFunctor (structureSheafRing X) x ⋙ modulePushforward f :=
  (modulePullbackPushforwardAdjunction f).comp (stalkSkyscraperAdjunction (structureSheafRing X) x)

/-- The functor `A ↦ 𝒪_{X,x} ⊗ A_{f(x)}` is left adjoint to the functor that sends an
`𝒪_{X,x}`-module to its skyscraper sheaf at `f(x)`. -/
def stalkBaseChangeAdjunction :
    stalkFunctor (structureSheafRing Y) (f.hom.base x) ⋙ stalkBaseChange f x ⊣
      ModuleCat.restrictScalars.{u, u, u} (stalkRingMap f x).hom ⋙
        skyscraperFunctor (structureSheafRing Y) (f.hom.base x) :=
  letI := structureStalkCommRing Y (f.hom.base x)
  letI := structureStalkCommRing X x
  (stalkSkyscraperAdjunction (structureSheafRing Y) (f.hom.base x)).comp
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (stalkRingMap f x).hom)

/-- The isomorphism `(f^* A)_x ≅ 𝒪_{X,x} ⊗ A_{f(x)}`, natural in `A` ([Stacks, Tag 0098]). -/
@[sga "6 VI 2.3.1" "partial"]
def stalkModulePullbackFunctorIso :
    modulePullback f ⋙ stalkFunctor (structureSheafRing X) x ≅
      stalkFunctor (structureSheafRing Y) (f.hom.base x) ⋙ stalkBaseChange f x :=
  ((conjugateIsoEquiv (stalkPullbackAdjunction f x) (stalkBaseChangeAdjunction f x)).symm
    (pushforwardSkyscraperIso f x)).symm

/-- The isomorphism `(f^* A)_x ≅ 𝒪_{X,x} ⊗ A_{f(x)}` ([Stacks, Tag 0098]). -/
def stalkModulePullbackIso (A : _root_.SheafOfModules.{u} (structureSheafRing Y)) :
    stalkObj (structureSheafRing X) x ((modulePullback f).obj A) ≅
      (stalkBaseChange f x).obj (stalkObj (structureSheafRing Y) (f.hom.base x) A) :=
  (stalkModulePullbackFunctorIso f x).app A

/-- The functor `N ↦ 𝒪_{X,x} ⊗ N` is additive. -/
instance stalkBaseChange_additive : (stalkBaseChange f x).Additive :=
  haveI : Limits.PreservesColimits (stalkBaseChange f x) :=
    letI := structureStalkCommRing Y (f.hom.base x)
    letI := structureStalkCommRing X x
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (stalkRingMap f x).hom).leftAdjoint_preservesColimits
  haveI := Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalkBaseChange f x)
  Functor.additive_of_preservesBinaryBiproducts _

/-- For a complex `A` of sheaves of modules, the isomorphism of complexes `(f^* A)_x ≅ 𝒪_{X,x} ⊗
A_{f(x)}`. -/
def stalkModulePullbackComplexIso {ι : Type*} (c : ComplexShape ι) :
    (modulePullback f).mapHomologicalComplex c ⋙
        (stalkFunctor (structureSheafRing X) x).mapHomologicalComplex c ≅
      (stalkFunctor (structureSheafRing Y) (f.hom.base x)).mapHomologicalComplex c ⋙
        (stalkBaseChange f x).mapHomologicalComplex c :=
  Functor.mapHomologicalComplexCompIso (Iso.refl _) c ≪≫
    NatIso.mapHomologicalComplex (stalkModulePullbackFunctorIso f x) c ≪≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) c).symm

end Main

end DCAG.RingedSpace

end
