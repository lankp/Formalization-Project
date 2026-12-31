/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/IntegralPushforwardBoundedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.GlobalSectionsClosed.InverseImage
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.EtaleCohomology.IntegralPushforwardExact
import SchemeTheory.TopologiesOnSchemes.SmallEtaleDenseSubsite

/-!
# Direct images along integral morphisms in a big étale site

## Main definitions

* `AlgebraicGeometry.SmallEtale.toEtaleSiteBaseChangeIso`: base change commutes with the functor
  from étale schemes of bounded size to all étale schemes.

## Main results

* `AlgebraicGeometry.SmallEtale.smallEtaleBaseChange_pushforward_preservesEpimorphisms`: the direct
  image of étale sheaves of sets along an integral morphism preserves epimorphisms.

## References

* [Stacks Project, Tag 04C2](https://stacks.math.columbia.edu/tag/04C2)
* [Stacks Project, Tag 021D](https://stacks.math.columbia.edu/tag/021D)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {S T : B.Scheme} (f : T ⟶ S)

/-- The morphism of schemes of a composition of étale `T`-schemes is the composition. -/
theorem comp_left_etale {A C D : T.obj.Etale} (a : A ⟶ C) (b : C ⟶ D) :
    (a ≫ b).left = a.left ≫ b.left := rfl

/-- The morphisms of the small étale site are morphisms over the base. -/
theorem w_inclusion {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    B.inclusion.map k.hom.left ≫ B.inclusion.map Y.obj.hom = B.inclusion.map X.obj.hom :=
  (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (CategoryTheory.Over.w k.hom))

/-- The morphism `X ×_S T ⟶ Y ×_S T` of a morphism `X ⟶ Y`, in the category of schemes of bounded
size. -/
noncomputable abbrev boundedBaseChangeMap {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    pullback X.obj.hom f ⟶ pullback Y.obj.hom f :=
  pullback.lift (pullback.fst X.obj.hom f ≫ k.hom.left) (pullback.snd X.obj.hom f)
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ pullback.fst X.obj.hom f ≫ z)
        (CategoryTheory.Over.w k.hom)).trans pullback.condition))

/-- The morphism `X ×_S T ⟶ Y ×_S T` of a morphism `X ⟶ Y`, in the category of all schemes. -/
noncomputable abbrev unboundedBaseChangeMap {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    pullback (B.inclusion.map X.obj.hom) (B.inclusion.map f) ⟶
      pullback (B.inclusion.map Y.obj.hom) (B.inclusion.map f) :=
  pullback.lift
    (pullback.fst (B.inclusion.map X.obj.hom) (B.inclusion.map f) ≫ B.inclusion.map k.hom.left)
    (pullback.snd (B.inclusion.map X.obj.hom) (B.inclusion.map f))
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ pullback.fst (B.inclusion.map X.obj.hom) (B.inclusion.map f) ≫ z)
        (w_inclusion B k)).trans pullback.condition))

/-- The morphism of schemes of the base change of `k` in the site of schemes of bounded size. -/
theorem toEtaleSiteBaseChange_map_left {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    (((AlgebraicGeometry.smallEtaleBaseChange B f) ⋙
        toEtaleSite B T.obj T.property).map k).left =
      B.inclusion.map (boundedBaseChangeMap B f k) := rfl

/-- The morphism of schemes of the base change of `k` in the site of all étale schemes. -/
theorem toEtaleSite_map_left {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    ((toEtaleSite B S.obj S.property ⋙
        DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).map k).left =
      unboundedBaseChangeMap B f k := rfl

/-- The fibre product `X ×_S T` in the category of schemes of bounded size is that in all schemes.
-/
noncomputable def toEtaleSiteBaseChangeComponent (X : SmallEtale B S.obj S.property) :
    ((AlgebraicGeometry.smallEtaleBaseChange B f) ⋙ toEtaleSite B T.obj T.property).obj X ≅
      (toEtaleSite B S.obj S.property ⋙
        DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).obj X :=
  MorphismProperty.Over.isoMk (PreservesPullback.iso B.inclusion X.obj.hom f)
    (PreservesPullback.iso_hom_snd B.inclusion X.obj.hom f)

/-- The morphism of schemes of `toEtaleSiteBaseChangeComponent`. -/
theorem toEtaleSiteBaseChangeComponent_hom_left (X : SmallEtale B S.obj S.property) :
    (toEtaleSiteBaseChangeComponent B f X).hom.left =
      (PreservesPullback.iso B.inclusion X.obj.hom f).hom := rfl

/-- Naturality of the isomorphism of fibre products, after the first projection. -/
theorem toEtaleSiteBaseChange_naturality_fst {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    (B.inclusion.map (boundedBaseChangeMap B f k) ≫
        (PreservesPullback.iso B.inclusion Y.obj.hom f).hom) ≫
      pullback.fst (B.inclusion.map Y.obj.hom) (B.inclusion.map f) =
    ((PreservesPullback.iso B.inclusion X.obj.hom f).hom ≫ unboundedBaseChangeMap B f k) ≫
      pullback.fst (B.inclusion.map Y.obj.hom) (B.inclusion.map f) := by
  rw [Category.assoc, PreservesPullback.iso_hom_fst, ← B.inclusion.map_comp,
    boundedBaseChangeMap, pullback.lift_fst, Category.assoc, unboundedBaseChangeMap,
    pullback.lift_fst, ← Category.assoc, PreservesPullback.iso_hom_fst, ← B.inclusion.map_comp]

/-- Naturality of the isomorphism of fibre products, after the second projection. -/
theorem toEtaleSiteBaseChange_naturality_snd {X Y : SmallEtale B S.obj S.property} (k : X ⟶ Y) :
    (B.inclusion.map (boundedBaseChangeMap B f k) ≫
        (PreservesPullback.iso B.inclusion Y.obj.hom f).hom) ≫
      pullback.snd (B.inclusion.map Y.obj.hom) (B.inclusion.map f) =
    ((PreservesPullback.iso B.inclusion X.obj.hom f).hom ≫ unboundedBaseChangeMap B f k) ≫
      pullback.snd (B.inclusion.map Y.obj.hom) (B.inclusion.map f) := by
  rw [Category.assoc, PreservesPullback.iso_hom_snd, ← B.inclusion.map_comp,
    boundedBaseChangeMap, pullback.lift_snd, Category.assoc, unboundedBaseChangeMap,
    pullback.lift_snd, PreservesPullback.iso_hom_snd]

/-- Base change along `f : T ⟶ S` commutes with the functor from étale schemes of bounded size to
all étale schemes. -/
noncomputable def toEtaleSiteBaseChangeIso :
    (AlgebraicGeometry.smallEtaleBaseChange B f) ⋙ toEtaleSite B T.obj T.property ≅
      toEtaleSite B S.obj S.property ⋙
        DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f) :=
  NatIso.ofComponents (toEtaleSiteBaseChangeComponent B f) fun k ↦ by
    apply MorphismProperty.Over.Hom.ext
    rw [comp_left_etale, comp_left_etale, toEtaleSiteBaseChangeComponent_hom_left,
      toEtaleSiteBaseChangeComponent_hom_left, toEtaleSiteBaseChange_map_left,
      toEtaleSite_map_left]
    exact pullback.hom_ext (toEtaleSiteBaseChange_naturality_fst B f k)
      (toEtaleSiteBaseChange_naturality_snd B f k)

/-- The direct image commutes with the restriction of sheaves to the étale schemes of bounded size.
-/
private noncomputable def pushforwardToEtaleSiteIso
    [(DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).IsContinuous
      S.obj.smallEtaleTopology T.obj.smallEtaleTopology] :
    (DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).sheafPushforwardContinuous
          (Type (u + 1)) S.obj.smallEtaleTopology T.obj.smallEtaleTopology ⋙
        (toEtaleSite B S.obj S.property).sheafPushforwardContinuous (Type (u + 1))
          (topology B S.obj S.property) S.obj.smallEtaleTopology ≅
      (toEtaleSite B T.obj T.property).sheafPushforwardContinuous (Type (u + 1))
          (topology B T.obj T.property) T.obj.smallEtaleTopology ⋙
        (AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous (Type (u + 1))
          (topology B S.obj S.property) (topology B T.obj T.property) :=
  have : (toEtaleSite B S.obj S.property ⋙
      DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).IsContinuous
      (topology B S.obj S.property) T.obj.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ S.obj.smallEtaleTopology _
  have : (AlgebraicGeometry.smallEtaleBaseChange B f ⋙
      toEtaleSite B T.obj T.property).IsContinuous
      (topology B S.obj S.property) T.obj.smallEtaleTopology :=
    Functor.isContinuous_comp _ _ _ (topology B T.obj T.property) _
  Functor.sheafPushforwardContinuousComp' (F := toEtaleSite B S.obj S.property)
      (G := DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f))
      (Iso.refl _) _ _ _ _ ≪≫
    Functor.sheafPushforwardContinuousIso (toEtaleSiteBaseChangeIso B f).symm _ _ _ ≪≫
      (Functor.sheafPushforwardContinuousComp'
        (F := AlgebraicGeometry.smallEtaleBaseChange B f)
        (G := toEtaleSite B T.obj T.property) (Iso.refl _) _ _ _ _).symm

/-- The direct image of étale sheaves of sets along an integral morphism preserves epimorphisms. -/
theorem smallEtaleBaseChange_pushforward_preservesEpimorphisms
    [IsIntegralHom (B.inclusion.map f)] :
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous (Type (u + 1))
      (topology B S.obj S.property) (topology B T.obj T.property)).PreservesEpimorphisms := by
  have : (DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).IsContinuous
      S.obj.smallEtaleTopology T.obj.smallEtaleTopology :=
    DCAG.EtaleCohomology.smallEtaleBaseChange_isContinuous (B.inclusion.map f)
  have : ((DCAG.EtaleCohomology.smallEtaleBaseChange
      (B.inclusion.map f)).sheafPushforwardContinuous (Type (u + 1))
      S.obj.smallEtaleTopology T.obj.smallEtaleTopology).PreservesEpimorphisms :=
    DCAG.EtaleCohomology.smallEtalePushforward_preservesEpimorphisms_of_isIntegralHom
      (B.inclusion.map f)
  have := Functor.preservesEpimorphisms_comp
    ((DCAG.EtaleCohomology.smallEtaleBaseChange (B.inclusion.map f)).sheafPushforwardContinuous
      (Type (u + 1)) S.obj.smallEtaleTopology T.obj.smallEtaleTopology)
    ((toEtaleSite B S.obj S.property).sheafPushforwardContinuous (Type (u + 1))
      (topology B S.obj S.property) S.obj.smallEtaleTopology)
  let e := ((toEtaleSite B T.obj T.property).sheafPushforwardContinuous (Type (u + 1))
    (topology B T.obj T.property) T.obj.smallEtaleTopology).asEquivalence
  have : (e.functor ⋙ (AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (Type (u + 1)) (topology B S.obj S.property)
      (topology B T.obj T.property)).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso (pushforwardToEtaleSiteIso B f)
  have := Functor.preservesEpimorphisms_comp e.inverse
    (e.functor ⋙ (AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (Type (u + 1)) (topology B S.obj S.property) (topology B T.obj T.property))
  exact Functor.PreservesEpimorphisms.of_iso
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso _ ≪≫ Functor.leftUnitor _)

end AlgebraicGeometry.SmallEtale
