/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/Smallness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

/-!
# Smallness of the type of finite open subspaces

Let `X ⟶ Y` be a morphism of algebraic spaces and `T` a scheme. The pairs of a morphism `T ⟶ Y` and
an open subspace of `T ×_Y X` that is finite over `T` form an essentially small type (Stacks 04PC).
Indeed, an open subspace is determined by its preimage in an étale chart.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
* [Stacks Project, Tag 04PC](https://stacks.math.columbia.edu/tag/04PC)
* [Stacks Project, Tag 05VM](https://stacks.math.columbia.edu/tag/05VM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry.Space

/-- Let `q : G ⟶ F` be a locally surjective morphism to a sheaf. A subfunctor `A` of `F` is
contained in a subsheaf `A'` if the preimage of `A` is contained in that of `A'`. -/
private lemma subfunctor_le_of_preimage_le_of_isLocallySurjective
    {C : Type v} [Category.{w, v} C] {J : GrothendieckTopology C} {F G : Cᵒᵖ ⥤ Type u}
    (A A' : Subfunctor F) (hF : Presheaf.IsSheaf J F) (hA' : Presheaf.IsSheaf J A'.toFunctor)
    (q : G ⟶ F) (hls : Presheaf.IsLocallySurjective J q)
    (hpre : A.preimage q ≤ A'.preimage q) : A ≤ A' := by
  intro U x hx
  have hF' := (CategoryTheory.isSheaf_iff_isSheaf_of_type J F).mp hF
  have hA'' := (CategoryTheory.isSheaf_iff_isSheaf_of_type J A'.toFunctor).mp hA'
  apply (A'.isSheaf_iff hF').1 hA'' U x
  apply J.superset_covering ?_ (Presheaf.imageSieve_mem J q x)
  rintro V f ⟨y, hy⟩
  have hyA : y ∈ (A.preimage q).obj (op V) := by
    change q.app (op V) y ∈ A.obj (op V)
    rw [hy]
    exact A.map f.op hx
  change F.map f.op x ∈ A'.obj (op V)
  rw [← hy]
  exact hpre _ hyA

/-- A surjective étale chart of an algebraic space is locally surjective for the fppf topology. -/
private lemma isLocallySurjective_of_isAlgebraicSpace (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {U : BigFppfOver B S hS} (a : yoneda.obj U ⟶ F)
    (ha : (MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a)
    (he : (MorphismProperty.presheaf
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) a := by
  let J := BigFppfOver.topology B S hS
  let Fsh : Sheaf J (Type u) := ⟨F, hF.isSheaf⟩
  let Ush : Sheaf J (Type u) := ⟨yoneda.obj U, (isAlgebraicSpace_yoneda B S hS U).isSheaf⟩
  let ash : Ush ⟶ Fsh := ⟨a⟩
  have hflat : (MorphismProperty.presheaf
      (MorphismProperty.inverseImage
        ((fun _ _ g ↦ Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g) :
          MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) a := by
    refine ⟨he.1, fun V W g fst snd sq ↦ ?_⟩
    have : Etale ((BigFppfOver.toScheme B S hS).map snd) := he.2 g fst snd sq
    exact ⟨inferInstance, inferInstance, ha.2 g fst snd sq⟩
  exact isLocallySurjective_of_representable_flat_locallyOfFinitePresentation_surjective
    B S hS ash hflat

/-- The open subset of a chart that an open subspace cuts out. -/
private noncomputable def openRangeCode (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {U : BigFppfOver B S hS} {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (A : Subfunctor F) (hA : IsOpenImmersion B S hS A.ι) (g : yoneda.obj U ⟶ F) :
    ((BigFppfOver.toScheme B S hS).obj U).Opens := by
  haveI : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hA.rep.snd g)) :=
    hA.property_snd g
  exact ((BigFppfOver.toScheme B S hS).map (hA.rep.snd g)).opensRange

/-- A point `z : W ⟶ U` of a chart `g` of `F` lies in a subfunctor `A` if and only if it factors
through the base change of `A` along `g`. -/
private lemma app_mem_iff_exists_comp_snd (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U W : BigFppfOver B S hS}
    {A : Subfunctor F} (hA : yoneda.relativelyRepresentable A.ι) (g : yoneda.obj U ⟶ F)
    (z : W ⟶ U) :
    g.app (op W) z ∈ A.obj (op W) ↔ ∃ l : W ⟶ hA.pullback g, l ≫ hA.snd g = z := by
  constructor
  · intro hz
    let α : yoneda.obj W ⟶ A.toFunctor := yonedaEquiv.symm ⟨g.app (op W) z, hz⟩
    have hcomm : α ≫ A.ι = yoneda.map z ≫ g := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      exact congrArg (A.ι.app (op W)) (Equiv.apply_symm_apply _ _)
    exact ⟨hA.lift α z hcomm, hA.lift_snd _ _ _⟩
  · rintro ⟨l, rfl⟩
    have hcomm : (yoneda.map l ≫ hA.fst g) ≫ A.ι = yoneda.map (l ≫ hA.snd g) ≫ g := by
      rw [Category.assoc, (hA.isPullback g).w, Functor.map_comp, Category.assoc]
    have h := congrArg yonedaEquiv hcomm
    rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
    exact h ▸ (yonedaEquiv (yoneda.map l ≫ hA.fst g)).property

/-- Two open subspaces that cut out the same open subset of a chart have the same preimage in the
chart. -/
private lemma preimage_eq_of_openRangeCode_eq (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    {A A' : Subfunctor F} (hA : IsOpenImmersion B S hS A.ι)
    (hA' : IsOpenImmersion B S hS A'.ι) (g : yoneda.obj U ⟶ F)
    (hcode : openRangeCode B S hS A hA g = openRangeCode B S hS A' hA' g) :
    A.preimage g = A'.preimage g := by
  let q := BigFppfOver.toScheme B S hS
  have hrange : Set.range (q.map (hA.rep.snd g)) = Set.range (q.map (hA'.rep.snd g)) := by
    have he := congrArg (fun O : (q.obj U).Opens ↦ (O : Set (q.obj U))) hcode
    simpa [openRangeCode, q, Scheme.Hom.coe_opensRange] using he
  have factor_iff (W : BigFppfOver B S hS) (A : Subfunctor F)
      (hA : IsOpenImmersion B S hS A.ι) (z : W ⟶ U) :
      g.app (op W) z ∈ A.obj (op W) ↔
        Set.range (q.map z) ⊆ Set.range (q.map (hA.rep.snd g)) := by
    rw [app_mem_iff_exists_comp_snd B S hS hA.rep g z]
    refine ⟨?_, BigFppfOver.exists_factor_of_range_le _ (hA.property_snd g) z⟩
    rintro ⟨l, rfl⟩
    rw [Functor.map_comp, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  ext V x
  change g.app V x ∈ A.obj V ↔ g.app V x ∈ A'.obj V
  rw [factor_iff V.unop A hA x, factor_iff V.unop A' hA' x, hrange]

/-- The open subspaces of an algebraic space form an essentially small type. -/
private lemma small_openSubspaceSubfunctors (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) :
    Small.{u} {A : Subfunctor F // IsOpenSubspace B S hS A} := by
  classical
  obtain ⟨U, a, ha, he⟩ := hF.exists_atlas
  have hls := isLocallySurjective_of_isAlgebraicSpace B S hS hF a ha he
  apply small_of_injective (f := fun A : {A : Subfunctor F // IsOpenSubspace B S hS A} ↦
    openRangeCode B S hS A.1 A.2.2 a)
  intro A A' hAA'
  apply Subtype.ext
  have hpre : A.1.preimage a = A'.1.preimage a :=
    preimage_eq_of_openRangeCode_eq B S hS A.2.2 A'.2.2 a hAA'
  exact le_antisymm
    (subfunctor_le_of_preimage_le_of_isLocallySurjective A.1 A'.1 hF.isSheaf A'.2.1.isSheaf a
      hls hpre.le)
    (subfunctor_le_of_preimage_le_of_isLocallySurjective A'.1 A.1 hF.isSheaf A.2.1.isSheaf a
      hls hpre.ge)

/-- The pairs of a morphism `T ⟶ Y` and an open subspace of `T ×_Y X` that is finite over `T` form
an essentially small type (Stacks 04PC). -/
theorem small_finiteOpenSubspace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (T : BigFppfOver B S hS) :
    Small.{u} (FiniteOpenSubspace B S hS f (schemeSpace T)) := by
  classical
  let base : Type (u + 1) := NatTrans (yoneda.obj T) Y.obj
  let fiber (a : base) : Type (u + 1) :=
    {A : Subfunctor (pullback a f.hom) // IsOpenSubspace B S hS A}
  have hbase : Small.{u} base := small_of_injective (f := yonedaEquiv) yonedaEquiv.injective
  have hfiber (a : base) : Small.{u} (fiber a) := small_openSubspaceSubfunctors B S hS
    (isAlgebraicSpace_pullback B S hS a f.hom (schemeSpace T).property X.property Y.property)
  have : Small.{u} (Σ a, fiber a) := inferInstance
  let encode : FiniteOpenSubspace B S hS f (schemeSpace T) → Σ a : base, fiber a :=
    fun p ↦ ⟨p.toBase.hom, ⟨p.subspace, p.isOpen⟩⟩
  apply small_of_injective (f := encode)
  intro p q hpq
  change encode p = encode q at hpq
  rcases p with ⟨pbase, psub, popen, pfinite⟩
  rcases q with ⟨qbase, qsub, qopen, qfinite⟩
  obtain rfl : pbase = qbase := ObjectProperty.hom_ext _ (congrArg Sigma.fst hpq)
  obtain rfl : psub = qsub := by
    injection hpq with _ hs
    exact congrArg Subtype.val hs
  congr

end AlgebraicGeometry.Space

end
