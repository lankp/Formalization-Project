/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/RelativeMayerVietoris/ShortComplexOfDirectImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Mayer--Vietoris short complex of direct-image functors

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `iU : U ⟶ X`, `iV : V ⟶ X` and
`iW : W ⟶ X` be open immersions with the image of `iW` contained in those of `iU` and `iV`.
Writing `a = iU ≫ f`, `b = iV ≫ f` and `c = iW ≫ f`, this file builds the short complex of
functors

`f_* ⟶ (a_* ∘ iU^*) ⊞ (b_* ∘ iV^*) ⟶ c_* ∘ iW^*`

of the relative Mayer--Vietoris sequence of Stacks 01EC, and computes its maps on sections.

## Main definitions

* `DCAG.Cohomology.RelativeMayerVietoris.immRestrict`: restriction of sheaves of modules
  along an open immersion of ringed spaces, as a pushforward along the image functor on opens.
* `DCAG.Cohomology.RelativeMayerVietoris.immRestrictAdjunction`: `immRestrict i` is left
  adjoint to `i_*`.
* `DCAG.Cohomology.RelativeMayerVietoris.immRestrictIsoPullback`: the isomorphism of
  `immRestrict i` with the pullback `i^*`.

## References

* [Stacks Project, Tag 01EC](https://stacks.math.columbia.edu/tag/01EC)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.RelativeMayerVietoris

variable {X Y Z U V W : RingedSpace.{u, u}}

/-- The pushforward of a composite of morphisms of ringed spaces is the composite of the
pushforwards. -/
@[ega "0 4.2.6"]
def pushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePushforward (f ≫ g) ≅ modulePushforward f ⋙ modulePushforward g :=
  pushforwardComp f g

/-- The pullback of a composite of morphisms of ringed spaces is the composite of the pullbacks,
in the reverse order. -/
def pullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    modulePullback (f ≫ g) ≅ modulePullback g ⋙ modulePullback f :=
  pullbackComp f g

/-! ### Restriction along an open immersion, with computable sections -/

section ImmRestrict

variable (i : Z ⟶ X) [H : SheafedSpace.IsOpenImmersion i]

/-- The image of an open immersion of ringed spaces, as an open subset of the target. -/
def immImage : Opens (X : TopCat) :=
  ⟨Set.range i.hom.base, H.base_open.isOpen_range⟩

/-- The functor `Opens Z ⥤ Opens X` taking the image under an open immersion `i : Z ⟶ X`. -/
noncomputable abbrev immOpensFunctor : Opens (Z : TopCat) ⥤ Opens (X : TopCat) :=
  SheafedSpace.IsOpenImmersion.opensFunctor i

/-- The image functor of an open immersion is continuous for the open-set topologies. -/
noncomputable instance immOpensFunctor_isContinuous : (immOpensFunctor i).IsContinuous
    (Opens.grothendieckTopology (Z : TopCat)) (Opens.grothendieckTopology (X : TopCat)) :=
  H.base_open.functor_isContinuous

/-- The adjunction between taking images and taking preimages of opens along an open
immersion. -/
noncomputable abbrev immOpensAdjunction : immOpensFunctor i ⊣ opensMap i :=
  H.base_open.isOpenMap.adjunction

/-- `AlgebraicGeometry.SheafedSpace.IsOpenImmersion.invApp`, the isomorphism
`𝒪_Z(W) ≅ 𝒪_X(i(W))`, as a morphism of presheaves of commutative rings. -/
noncomputable def invAppNatTrans : Z.presheaf ⟶ (immOpensFunctor i).op ⋙ X.presheaf where
  app W := SheafedSpace.IsOpenImmersion.invApp i W.unop
  naturality _ _ ι := SheafedSpace.IsOpenImmersion.inv_naturality i ι

/-- The comparison of structure sheaves along the image functor of an open immersion. -/
noncomputable def immStructureSheafHom : structureSheafRing Z ⟶
    ((immOpensFunctor i).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (Z : TopCat))
      (Opens.grothendieckTopology (X : TopCat))).obj (structureSheafRing X) :=
  ObjectProperty.homMk (Functor.whiskerRight (invAppNatTrans i) (forget₂ CommRingCat RingCat))

/-- Restriction of sheaves of modules along an open immersion `i : Z ⟶ X`, as pushforward
along the image functor on opens.  Its sections over an open `W` of `Z` are the sections of the
original over `i(W)`. -/
noncomputable def immRestrict :
    SheafOfModules.{u} (structureSheafRing X) ⥤ SheafOfModules.{u} (structureSheafRing Z) :=
  SheafOfModules.pushforward (immStructureSheafHom i)

/-- Restricting a section of `𝒪_X` to `i(i⁻¹S)` is applying `i^♯` and then the comparison
`immStructureSheafHom i`. -/
lemma immCounitCondition :
    Functor.whiskerRight (NatTrans.op (immOpensAdjunction i).counit) (structureSheafRing X).obj =
      (structureSheafHom i).hom ≫
        (opensMap i).op.whiskerLeft (immStructureSheafHom i).hom := by
  refine NatTrans.ext (funext fun V => ?_)
  change (forget₂ CommRingCat.{u} RingCat.{u}).map
      (X.presheaf.map ((immOpensAdjunction i).counit.app V.unop).op) = _
  rw [show ((immOpensAdjunction i).counit.app V.unop).op =
    (homOfLE (Set.image_preimage_subset i.hom.base V.unop.1)).op from
      congrArg Quiver.Hom.op (Subsingleton.elim _ _),
    ← SheafedSpace.IsOpenImmersion.app_invApp i V.unop, Functor.map_comp]
  rfl

/-- The comparison `immStructureSheafHom i` followed by `i^♯` and the restriction along
`W ≤ i⁻¹(i(W))` is the identity of `𝒪_Z`. -/
lemma immUnitCondition :
    (immStructureSheafHom i).hom ≫
        (immOpensFunctor i).op.whiskerLeft (structureSheafHom i).hom ≫
      Functor.whiskerRight (NatTrans.op (immOpensAdjunction i).unit) (structureSheafRing Z).obj =
        𝟙 (structureSheafRing Z).obj := by
  refine NatTrans.ext (funext fun W => ?_)
  change (forget₂ CommRingCat.{u} RingCat.{u}).map
        (SheafedSpace.IsOpenImmersion.invApp i W.unop) ≫
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (i.hom.c.app (op ((immOpensFunctor i).obj W.unop))) ≫
      (forget₂ CommRingCat.{u} RingCat.{u}).map
        (Z.presheaf.map ((immOpensAdjunction i).unit.app W.unop).op) = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
    SheafedSpace.IsOpenImmersion.invApp_app, ← Functor.map_comp]
  exact (congrArg (forget₂ CommRingCat.{u} RingCat.{u}).map
    ((congrArg Z.presheaf.map (Subsingleton.elim _ (𝟙 (op W.unop)))).trans
      (Z.presheaf.map_id _))).trans ((forget₂ CommRingCat.{u} RingCat.{u}).map_id _)

/-- Restriction along an open immersion is left adjoint to pushforward along it. -/
noncomputable def immRestrictAdjunction : immRestrict i ⊣ modulePushforward i :=
  SheafOfModules.pushforwardPushforwardAdj (immOpensAdjunction i) (immStructureSheafHom i)
    (structureSheafHom i) (immCounitCondition i) (immUnitCondition i)

/-- Restriction along an open immersion is isomorphic to the pullback along it. -/
noncomputable def immRestrictIsoPullback : immRestrict i ≅ modulePullback i :=
  (immRestrictAdjunction i).leftAdjointUniq (modulePullbackPushforwardAdjunction i)

/-- Restriction along an open immersion is a right adjoint. -/
instance immRestrict_isRightAdjoint : (immRestrict i).IsRightAdjoint :=
  have : (PresheafOfModules.pushforward (immStructureSheafHom i).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  SheafOfModules.instIsRightAdjointPushforward (immStructureSheafHom i)

/-- Restriction along an open immersion preserves finite limits. -/
instance immRestrict_preservesFiniteLimits : PreservesFiniteLimits (immRestrict i) :=
  inferInstance

/-- Restriction along an open immersion preserves finite colimits. -/
instance immRestrict_preservesFiniteColimits : PreservesFiniteColimits (immRestrict i) :=
  have : (immRestrict i).IsLeftAdjoint := ⟨_, ⟨immRestrictAdjunction i⟩⟩
  inferInstance

/-- Pullback along an open immersion preserves finite limits. -/
instance modulePullback_preservesFiniteLimits_of_isOpenImmersion :
    PreservesFiniteLimits (modulePullback i) :=
  preservesFiniteLimits_of_natIso (immRestrictIsoPullback i)

end ImmRestrict

end DCAG.Cohomology.RelativeMayerVietoris

end
