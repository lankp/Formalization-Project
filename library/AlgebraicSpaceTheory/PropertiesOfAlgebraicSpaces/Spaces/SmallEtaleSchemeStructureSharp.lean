/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSchemeStructureSharp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing

/-!
# The map of structure sheaves of a representable morphism

Let $f : X → Y$ be a representable morphism of algebraic spaces over $S$. The sections of $f_*𝒪_X$
over an étale chart $V$ of $Y$ are the functions on the scheme $X ×_Y V$, and $f^♯ : 𝒪_Y → f_*𝒪_X$
is the pullback of functions along $X ×_Y V → V$. For a morphism of schemes this is the map of
structure sheaves of the small étale sites.

## Main definitions

* `AlgebraicGeometry.Space.chartProjectionSharp`: the homomorphism from $f_*𝒪_X$ to the restriction
  of $𝒪_X$ along $V ↦ X ×_Y V$.
* `AlgebraicGeometry.Space.chartProjectionSharpDirectImage`: the same for the other form of the
  direct image.
* `AlgebraicGeometry.Space.cartesianProjectionSharp`: the pullback of functions along $X ×_Y V → V$.

## Main results

* `AlgebraicGeometry.Space.isIso_chartProjectionSharp`: $f_*𝒪_X$ is the restriction of $𝒪_X$.
* `AlgebraicGeometry.Space.structureSharp_comp_chartProjectionSharpDirectImage`: $f^♯$ is the
  pullback of functions along $X ×_Y V → V$.
* `AlgebraicGeometry.Space.fSharp_comp_chartProjectionSharpDirectImage`: the same for the morphism
  of ringed topoi.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The value of $f^♯$ on the chart $X ×_Y V$ is the pullback of functions along $X ×_Y V → V$. -/
theorem chartProjection_structureMapApp_chartBaseChangeArrow (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1)
    (x : ToType ((structureRingSheaf B S hS Y).obj.obj (op V))) :
    (chartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app
        (structureSetSheaf B S hS X) (structureMapApp B S hS f V x) =
      (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map (hf.snd V.1.hom)).op).hom x :=
  (chartProjection_structureMapApp B S hS f V (chartBaseChangeArrow B S hS f hf V) x).trans
    (congrArg (fun g ↦ (forget CommRingCat.{u}).map
        (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map g).op) x)
      (chartBaseChangeMap_chartBaseChangeArrow B S hS f hf V))

/-- The sections of $f_*𝒪_X$ over an étale chart $V$ of $Y$ are the sections of $𝒪_X$ over $X ×_Y
V$. -/
theorem bijective_chartProjection_chartBaseChangeArrow (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) (V : SmallEtale B S hS Y.1) :
    Function.Bijective ((chartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)).app
      (structureSetSheaf B S hS X)) := by
  have h : IsIso (((Functor.RightExtension.mk _
      ((comparisonFunctor B S hS X).op.ranCounit.app
        (structureSetSheaf B S hS X).obj)).coneAt
      (op (chartBaseChange B S hS f V))).π.app (chartBaseChangeArrow B S hS f hf V)) :=
    (chartIsLimit B S hS f V).isIso_π_app_of_isInitial _
      (chartBaseChangeArrowIsInitial B S hS f hf V)
  have hb := (isIso_iff_bijective _).mp h
  refine ⟨fun a b hab ↦ hb.1 ?_, fun y ↦ ?_⟩
  · exact (chartProjection_app_apply B S hS f V _ a).symm.trans
      (hab.trans (chartProjection_app_apply B S hS f V _ b))
  · obtain ⟨a, ha⟩ := hb.2 y
    exact ⟨a, (chartProjection_app_apply B S hS f V _ a).trans ha⟩

/-! ### The direct image of the structure sheaf -/

/-- For a morphism `m : V₂ ⟶ V₁` of charts of $Y$, the chart $X ×_Y V₂$ over $X ×_Y V₁$. -/
abbrev chartBaseChangeArrowShift (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₂ ⟶ V₁) :
    StructuredArrow (op (chartBaseChange B S hS f V₁)) (comparisonFunctor B S hS X).op :=
  StructuredArrow.mk (Y := op ((smallBaseChange B S hS f hf).obj V₂))
    (((spacesBaseChange B S hS f).functor.map ((comparisonFunctor B S hS Y).map m)).op ≫
      (chartBaseChangeArrow B S hS f hf V₂).hom)

/-- For a morphism `m : V₂ ⟶ V₁` of charts of $Y$, the morphism from $X ×_Y V₂$ to $X ×_Y V₁$ over
$X ×_Y V₁$. -/
def chartBaseChangeArrowShiftHom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    {V₁ V₂ : SmallEtale B S hS Y.1} (m : V₂ ⟶ V₁) :
    chartBaseChangeArrow B S hS f hf V₁ ⟶ chartBaseChangeArrowShift B S hS f hf m := by
  refine StructuredArrow.homMk ((smallBaseChange B S hS f hf).map m).op ?_
  exact Quiver.Hom.unop_inj ((smallBaseChangeComparison B S hS f hf).hom.naturality m)

/-- The homomorphism from the sections of $f_*𝒪_X$ over $V$ to the functions on $X ×_Y V$. -/
def chartProjectionRingHom (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) :
    (pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
        (smallEtaleDirectImageRan B S hS f) (structureRingSheaf B S hS X)).obj.obj (op V) ⟶
      (structureRingSheaf B S hS X).obj.obj (op ((smallBaseChange B S hS f hf).obj V)) :=
  letI := ringObjRing (structureRingSheaf B S hS X)
    (smallEtaleDirectImageRan B S hS f ⋙ sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V))
  let p := chartProjection B S hS f V (chartBaseChangeArrow B S hS f hf V)
  RingCat.ofHom
    { toFun := p.app (structureSetSheaf B S hS X)
      map_add' := fun x y ↦ (ringAddObj_naturality (structureRingSheaf B S hS X) p x y).trans
        (sectionsFunctor_map_ringAddHom (structureRingSheaf B S hS X) _ _ _)
      map_mul' := fun x y ↦ (ringMulObj_naturality (structureRingSheaf B S hS X) p x y).trans
        (sectionsFunctor_map_ringMulHom (structureRingSheaf B S hS X) _ _ _)
      map_zero' := (ringZeroObj_naturality (structureRingSheaf B S hS X) p).trans
        (sectionsFunctor_map_ringZeroHom (structureRingSheaf B S hS X) _ default)
      map_one' := (ringOneObj_naturality (structureRingSheaf B S hS X) p).trans
        (sectionsFunctor_map_ringOneHom (structureRingSheaf B S hS X) _ default) }

/-- The homomorphism of sheaves of rings from $f_*𝒪_X$ to the restriction of $𝒪_X$ along $V ↦ X ×_Y
V$. -/
def chartProjectionSharp (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    pullbackRingSheaf.{u, u, u, u + 1, u, u + 1} (SmallEtale.topology B S hS Y.1)
        (smallEtaleDirectImageRan B S hS f) (structureRingSheaf B S hS X) ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (structureRingSheaf B S hS X) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  { hom :=
    { app := fun V ↦ chartProjectionRingHom B S hS f hf V.unop
      naturality := fun Z₁ Z₂ h ↦ by
        refine RingCat.hom_ext (RingHom.ext fun a ↦ ?_)
        exact (chartProjection_map B S hS f h.unop
            (chartBaseChangeArrow B S hS f hf Z₂.unop) a).trans
          (chartProjection_naturality B S hS f Z₁.unop
            (chartBaseChangeArrowShiftHom B S hS f hf h.unop) a) } }

/-- The homomorphism from $f_*𝒪_X$ to the restriction of $𝒪_X$ along $V ↦ X ×_Y V$ is an
isomorphism. -/
instance isIso_chartProjectionSharp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    IsIso (chartProjectionSharp B S hS f hf) := by
  let := isContinuous_smallBaseChange B S hS f hf
  have happ : ∀ Z, IsIso ((chartProjectionSharp B S hS f hf).hom.app Z) := fun Z ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_chartProjection_chartBaseChangeArrow B S hS f hf Z.unop
  have hpre : IsIso ((chartProjectionSharp B S hS f hf).hom) := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf (SmallEtale.topology B S hS Y.1) RingCat.{u}).map
    (chartProjectionSharp B S hS f hf)) := hpre
  exact isIso_of_reflects_iso _ (sheafToPresheaf (SmallEtale.topology B S hS Y.1) RingCat.{u})

/-! ### The pullback of functions -/

/-- The projections $X ×_Y V → V$, as morphisms of schemes natural in $V$. -/
def cartesianProjection (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :
    (smallBaseChange B S hS f hf ⋙ SmallEtale.toOver B S hS X.1) ⋙
        BigFppfOver.toScheme B S hS ⟶
      SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS :=
  Functor.whiskerRight (smallBaseChangeProjection B S hS f hf) (BigFppfOver.toScheme B S hS)

/-- The pullback of functions along $X ×_Y V → V$, as a homomorphism of sheaves of rings on the
small étale site of $Y$. -/
def cartesianProjectionSharp (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    structureRingSheaf B S hS Y ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (structureRingSheaf B S hS X) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  ⟨Functor.whiskerRight
    (Functor.whiskerRight (NatTrans.op (cartesianProjection B S hS f hf)) Scheme.Γ)
    (forget₂ CommRingCat.{u} RingCat.{u})⟩

/-! ### Comparison -/

/-- The morphism $f^♯ : 𝒪_Y → f_*𝒪_X$ is the pullback of functions along $X ×_Y V → V$, with the
direct image as a right Kan extension. -/
theorem structureSharpRan_comp_chartProjectionSharp (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    structureSharpRan B S hS f ≫ chartProjectionSharp B S hS f hf =
      cartesianProjectionSharp B S hS f hf := by
  let := isContinuous_smallBaseChange B S hS f hf
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext Z
  refine RingCat.hom_ext (RingHom.ext fun x ↦ ?_)
  exact chartProjection_structureMapApp_chartBaseChangeArrow B S hS f hf Z.unop x

/-- The homomorphism from $f_*𝒪_X$ to the restriction of $𝒪_X$ along $V ↦ X ×_Y V$, with the direct
image as in `AlgebraicGeometry.Space.structureSharp`. -/
def chartProjectionSharpDirectImage (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    structureRingSheafDirectImage B S hS f ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous RingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (structureRingSheaf B S hS X) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom ≫
    chartProjectionSharp B S hS f hf

/-- The homomorphisms of sheaves of rings induced by an isomorphism of functors and by its inverse
compose to the identity. -/
private theorem pullbackRingSheafMapOfNatTrans_hom_comp_inv.{w, w', v, v', t, t'}
    {C : Type t} [Category.{v} C] {D : Type t'} [Category.{v'} D]
    (J : GrothendieckTopology C) {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
    {Φ Φ' : Sheaf K (Type w') ⥤ Sheaf J (Type w)}
    [PreservesFiniteProducts Φ] [PreservesFiniteProducts Φ']
    (O : Sheaf K RingCat.{w'}) (ε : Φ ≅ Φ') :
    pullbackRingSheafMapOfNatTrans J O ε.hom ≫ pullbackRingSheafMapOfNatTrans J O ε.inv = 𝟙 _ :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ RingCat.hom_ext (RingHom.ext fun x ↦
    congrFun (congrArg (fun m ↦ m.hom.app U) (ε.hom_inv_id_app (Sheaf.ringSheaf O))) x)))

/-- The passage between the two forms of the direct image and back is the identity. -/
private theorem pullbackRingSheafMapOfNatTrans_ranIso_inv_hom (f : X ⟶ Y) :
    pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv ≫
        pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom =
      𝟙 _ :=
  pullbackRingSheafMapOfNatTrans_hom_comp_inv _ _ (smallEtaleDirectImageRanIso B S hS f).symm

/-- The passage between the two forms of the direct image and back is the identity. -/
private theorem pullbackRingSheafMapOfNatTrans_ranIso_hom_inv (f : X ⟶ Y) :
    pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom ≫
        pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv =
      𝟙 _ :=
  pullbackRingSheafMapOfNatTrans_hom_comp_inv _ _ (smallEtaleDirectImageRanIso B S hS f)

/-- The sections of $f_*𝒪_X$ over $V$ are the functions on $X ×_Y V$: the homomorphism of sheaves of
rings is an isomorphism. -/
instance isIso_chartProjectionSharpDirectImage (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    IsIso (chartProjectionSharpDirectImage B S hS f hf) := by
  let := isContinuous_smallBaseChange B S hS f hf
  have h1 : IsIso (pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom) :=
    ⟨⟨_, pullbackRingSheafMapOfNatTrans_ranIso_hom_inv B S hS f,
      pullbackRingSheafMapOfNatTrans_ranIso_inv_hom B S hS f⟩⟩
  have hd : chartProjectionSharpDirectImage B S hS f hf =
      pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom ≫
        chartProjectionSharp B S hS f hf := rfl
  rw [hd]
  infer_instance

/-- The morphism $f^♯ : 𝒪_Y → f_*𝒪_X$ is the pullback of functions along $X ×_Y V → V$, for the
étale charts $V$ of $Y$. -/
@[stacks 03G8 "part (2): the structure map is pullback along the cartesian projection"]
theorem structureSharp_comp_chartProjectionSharpDirectImage (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    structureSharp B S hS f ≫ chartProjectionSharpDirectImage B S hS f hf =
      cartesianProjectionSharp B S hS f hf := by
  let := isContinuous_smallBaseChange B S hS f hf
  have hdef : structureSharp B S hS f = structureSharpRan B S hS f ≫
      pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
        (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv := rfl
  have hd : chartProjectionSharpDirectImage B S hS f hf =
      pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
          (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).hom ≫
        chartProjectionSharp B S hS f hf := rfl
  rw [hdef, hd, Category.assoc, ← Category.assoc
    (pullbackRingSheafMapOfNatTrans (SmallEtale.topology B S hS Y.1)
      (structureRingSheaf B S hS X) (smallEtaleDirectImageRanIso B S hS f).inv),
    pullbackRingSheafMapOfNatTrans_ranIso_inv_hom, Category.id_comp]
  exact structureSharpRan_comp_chartProjectionSharp B S hS f hf

/-- The pullback of functions along $X ×_Y V → V$, as a homomorphism of sheaves of commutative
rings. -/
def cartesianProjectionSharpCommRing (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    (smallEtaleRingedTopos B S hS Y).O ⟶
      ((smallBaseChange B S hS f hf).sheafPushforwardContinuous CommRingCat.{u}
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).obj
        (smallEtaleRingedTopos B S hS X).O :=
  letI := isContinuous_smallBaseChange B S hS f hf
  ⟨Functor.whiskerRight (NatTrans.op (cartesianProjection B S hS f hf)) Scheme.Γ⟩

/-- The homomorphism of sheaves of rings underlying the pullback of functions along $X ×_Y V → V$.
-/
theorem sheafCompose_cartesianProjectionSharpCommRing (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    (sheafCompose (SmallEtale.topology B S hS Y.1)
          (forget₂ CommRingCat.{u} RingCat.{u})).map
        (cartesianProjectionSharpCommRing B S hS f hf) =
      cartesianProjectionSharp B S hS f hf := rfl

/-- The morphism $f^♯$ of the morphism of small étale ringed topoi of $f$ is the pullback of
functions along $X ×_Y V → V$, for the étale charts $V$ of $Y$. -/
@[stacks 03G8 "part (2): the same for the structure map of the morphism of ringed topoi"]
theorem fSharp_comp_chartProjectionSharpDirectImage (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom) :
    letI := isContinuous_smallBaseChange B S hS f hf
    (sheafCompose (SmallEtale.topology B S hS Y.1)
            (forget₂ CommRingCat.{u} RingCat.{u})).map
          (smallEtaleRingedToposHom B S hS f).fSharp ≫
        chartProjectionSharpDirectImage B S hS f hf =
      cartesianProjectionSharp B S hS f hf := by
  let := isContinuous_smallBaseChange B S hS f hf
  rw [forgetCommRingSheaf_map_fSharp]
  exact structureSharp_comp_chartProjectionSharpDirectImage B S hS f hf

end AlgebraicGeometry.Space

end
