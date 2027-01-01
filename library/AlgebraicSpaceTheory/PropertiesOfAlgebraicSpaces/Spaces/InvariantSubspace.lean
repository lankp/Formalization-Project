/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvariantSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.Descent.FpqcLocalAtTarget

/-!
# Subspaces of an algebraic space and invariant subschemes of a chart

Let `X` be an algebraic space over `S`, `φ : U ⟶ X` a surjective étale chart and `R = U ×_X U`.  A
subscheme of `U` is invariant if its two pullbacks to `R` agree.  Pullback along `φ` is a bijection
from the locally closed subspaces of `X` to the invariant immersed subschemes of `U`; this file has
the two directions, without the descent of immersions.

## Main definitions

* `AlgebraicGeometry.Space.subschemePoints`: the functor of points of a subscheme of an object of
  the site.
* `AlgebraicGeometry.Space.IsInvariantSubscheme`: a subscheme of a chart is invariant.
* `AlgebraicGeometry.Space.invariantSubspace`: the subfunctor of `X` given by a subscheme of a
  chart. Its sections are those all of whose lifts to the chart factor through the subscheme.

## Main results

* `AlgebraicGeometry.Space.preimage_invariantSubspace`: for an invariant subscheme, the preimage of
  this subfunctor in the chart is the functor of points of the subscheme.
* `AlgebraicGeometry.Space.exists_invariantSubspace_eq`: every locally closed subspace of `X` is
  given by an invariant immersed subscheme.
* `AlgebraicGeometry.Space.subschemePoints_injective`: an immersed subscheme is determined by its
  functor of points.

## Implementation notes

`invariantSubspace` quantifies over all lifts after an arbitrary base change, not only over the
canonical lift to the fibre product.  Both functoriality and the sheaf condition are then immediate.

## References

* [Stacks Project, Tag 07TW](https://stacks.math.columbia.edu/tag/07TW)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
* [Stacks Project, Tag 03I2](https://stacks.math.columbia.edu/tag/03I2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.Subfunctor

/-- The preimage of a subfunctor along a morphism of functors to types is a fibre product. -/
@[sga "3 VIB 6.2.4" "Example 6.2.4 a)"]
theorem isPullback_fromPreimage {C : Type u} [Category.{v} C] {F G : C ⥤ Type v}
    (W : Subfunctor G) (p : F ⟶ G) :
    IsPullback (W.fromPreimage p) ((W.preimage p).ι) W.ι p := by
  have hsq : CommSq (W.fromPreimage p) ((W.preimage p).ι) W.ι p := ⟨W.fromPreimage_ι p⟩
  have hle : Subfunctor.range (Limits.pullback.snd W.ι p) ≤ W.preimage p := by
    rintro T y ⟨z, rfl⟩
    have h := ConcreteCategory.congr_hom
      (congr_app (Limits.pullback.condition (f := W.ι) (g := p)) T) z
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    change p.app T _ ∈ W.obj T
    rw [← h]
    exact ((Limits.pullback.fst W.ι p).app T z).2
  refine IsPullback.of_iso_pullback hsq
    ⟨Limits.pullback.lift (W.fromPreimage p) ((W.preimage p).ι) (W.fromPreimage_ι p),
      Subfunctor.lift (Limits.pullback.snd W.ι p) hle, ?_, ?_⟩
    (Limits.pullback.lift_fst _ _ _) (Limits.pullback.lift_snd _ _ _)
  · rw [← cancel_mono (W.preimage p).ι, Category.assoc, Subfunctor.lift_ι,
      Limits.pullback.lift_snd, Category.id_comp]
  · apply Limits.pullback.hom_ext
    · rw [← cancel_mono W.ι]
      simp only [Category.assoc, Category.id_comp, Limits.pullback.lift_fst_assoc,
        W.fromPreimage_ι p, Subfunctor.lift_ι_assoc, ← Limits.pullback.condition]
    · rw [Category.assoc, Limits.pullback.lift_snd, Subfunctor.lift_ι, Category.id_comp]

/-- The morphism from the source of a monomorphism `p` to a subfunctor equal to the range of `p` is
an isomorphism. -/
theorem isIso_lift {C : Type u} [Category.{v} C] {F G : C ⥤ Type v}
    {W : Subfunctor G} {p : F ⟶ G} [Mono p] (h : Subfunctor.range p ≤ W)
    (h' : W ≤ Subfunctor.range p) : IsIso (Subfunctor.lift p h) := by
  have hmono : Mono (Subfunctor.lift p h) := mono_of_mono_fac (Subfunctor.lift_ι p h)
  rw [NatTrans.isIso_iff_isIso_app]
  intro T
  rw [isIso_iff_bijective]
  refine ⟨?_, ?_⟩
  · rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app _).1 hmono T
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := h' T hy
    exact ⟨z, Subtype.ext hz⟩

/-- A monomorphism `i : E ⟶ F` whose range is the preimage of a subfunctor `W` along `p : F ⟶ G` is
the base change of the inclusion of `W` along `p`. -/
theorem exists_isPullback_of_range_eq_preimage {C : Type u} [Category.{v} C] {E F G : C ⥤ Type v}
    {W : Subfunctor G} {p : F ⟶ G} {i : E ⟶ F} [Mono i] (h : Subfunctor.range i = W.preimage p) :
    ∃ k : E ⟶ W.toFunctor, IsPullback k i W.ι p := by
  have := isIso_lift h.le h.ge
  refine ⟨Subfunctor.lift i h.le ≫ W.fromPreimage p, (isPullback_fromPreimage W p).of_iso
    (asIso (Subfunctor.lift i h.le)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) ?_
    (by simp) (by simp)⟩
  rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp]
  exact Subfunctor.lift_ι i h.le

/-- The section of a presheaf given by a morphism from a representable presheaf lies in a subfunctor
exactly when the morphism factors through the subfunctor. -/
theorem mem_obj_iff_exists {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Type v} (V : Subfunctor F)
    {T : C} (ψ : yoneda.obj T ⟶ F) :
    yonedaEquiv ψ ∈ V.obj (Opposite.op T) ↔
      ∃ χ : yoneda.obj T ⟶ V.toFunctor, χ ≫ V.ι = ψ := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ : ∃ y : V.toFunctor.obj (Opposite.op T),
        (y : F.obj (Opposite.op T)) = yonedaEquiv ψ := ⟨⟨yonedaEquiv ψ, h⟩, rfl⟩
    refine ⟨yonedaEquiv.symm y, ?_⟩
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨χ, rfl⟩
    rw [yonedaEquiv_comp]
    exact (yonedaEquiv χ).2

end CategoryTheory.Subfunctor

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The functor of points of a subscheme of an object of the site -/

section Subscheme

variable {U : BigFppfOver B S hS}

/-- The functor of points of a subscheme of an object `U` of the site, as a subfunctor of the
functor of points of `U`. -/
def subschemePoints (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)) :
    Subfunctor (yoneda.obj U) where
  obj T := {f | ∃ g : (BigFppfOver.toScheme B S hS).obj T.unop ⟶ (Z : Scheme.{u}),
    g ≫ Z.arrow = (BigFppfOver.toScheme B S hS).map f}
  map := by
    intro T T' i f ⟨g, hg⟩
    refine ⟨(BigFppfOver.toScheme B S hS).map i.unop ≫ g, ?_⟩
    rw [Category.assoc, hg]
    exact ((BigFppfOver.toScheme B S hS).map_comp i.unop f).symm

/-- A morphism of the site is a point of a subscheme of its target exactly when its morphism of
schemes factors through the subscheme. -/
theorem mem_subschemePoints_iff {Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)}
    {T : (BigFppfOver B S hS)ᵒᵖ} (f : (yoneda.obj U).obj T) :
    f ∈ (subschemePoints B S hS Z).obj T ↔
      Z.Factors ((BigFppfOver.toScheme B S hS).map f) :=
  (Subobject.factors_iff _ _).symm

/-- The source of an immersion into a scheme of a big fppf site lies in the site. -/
theorem contains_of_isImmersion {T Y : Scheme.{u}} (hY : B.Contains Y) (f : T ⟶ Y)
    [AlgebraicGeometry.IsImmersion f] : B.Contains T :=
  Scheme.size_lt_of_isClosedImmersion f.liftCoborder
    (Scheme.size_lt_of_isOpenImmersion f.coborderRange.ι hY)

variable (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hZ : AlgebraicGeometry.IsImmersion Z.arrow)

/-- An immersed subscheme of an object `U` of the site, as an object of the site. -/
noncomputable def subschemeObject : BigFppfOver B S hS :=
  haveI := hZ
  Over.mk (⟨Z.arrow ≫ U.hom.hom⟩ :
    B.obj (contains_of_isImmersion B U.left.2 Z.arrow) ⟶ B.obj hS)

/-- The inclusion of an immersed subscheme of `U` as a morphism of the site. -/
noncomputable def subschemeι : subschemeObject B S hS Z hZ ⟶ U :=
  Over.homMk (⟨Z.arrow⟩) rfl

/-- The morphism of schemes of `AlgebraicGeometry.Space.subschemeι` is the arrow of the subobject.
-/
@[simp]
theorem toScheme_map_subschemeι :
    (BigFppfOver.toScheme B S hS).map (subschemeι B S hS Z hZ) = Z.arrow := rfl

include hZ in
/-- An immersed subscheme of an object of the site is isomorphic to the source of a morphism of the
site. -/
theorem exists_presentation : ∃ (V : BigFppfOver B S hS) (i : V ⟶ U)
    (e : (BigFppfOver.toScheme B S hS).obj V ≅ (Z : Scheme.{u})),
      e.hom ≫ Z.arrow = (BigFppfOver.toScheme B S hS).map i :=
  ⟨subschemeObject B S hS Z hZ, subschemeι B S hS Z hZ, Iso.refl _, Category.id_comp _⟩

end Subscheme

/-! ### Subschemes presented by a morphism of the site -/

section Presented

variable {U V : BigFppfOver B S hS}
    {Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)} (i : V ⟶ U)
    (e : (BigFppfOver.toScheme B S hS).obj V ≅ (Z : Scheme.{u}))
    (he : e.hom ≫ Z.arrow = (BigFppfOver.toScheme B S hS).map i)

include he in
/-- The morphism of schemes of a morphism presenting a subscheme is a monomorphism. -/
theorem mono_toScheme_map_of_presentation :
    Mono ((BigFppfOver.toScheme B S hS).map i) := by
  rw [← he]
  infer_instance

include he in
/-- A morphism of the site presenting a subscheme has the same properties, among those stable under
isomorphism, as the arrow of the subscheme. -/
theorem property_toScheme_map_iff_of_presentation (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] :
    P ((BigFppfOver.toScheme B S hS).map i) ↔ P Z.arrow := by
  rw [← he]
  exact MorphismProperty.cancel_left_of_respectsIso P _ _

include he in
/-- A morphism of schemes factors through a presented subscheme exactly when it factors through the
presenting morphism. -/
theorem factors_iff_exists_comp {T : Scheme.{u}}
    (k : T ⟶ (BigFppfOver.toScheme B S hS).obj U) :
    Z.Factors k ↔ ∃ g : T ⟶ (BigFppfOver.toScheme B S hS).obj V,
      g ≫ (BigFppfOver.toScheme B S hS).map i = k := by
  refine ⟨fun h ↦ ⟨Z.factorThru k h ≫ e.inv, ?_⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [← he, Category.assoc, e.inv_hom_id_assoc]
    exact Subobject.factorThru_arrow _ _ _
  · rw [← hg, ← he, ← Category.assoc]
    exact Subobject.factors_comp_arrow _

include he in
/-- The functor of points of a subscheme of `U` presented by a morphism `i` of the site is the range
of `yoneda.map i`. -/
theorem subschemePoints_eq_range :
    subschemePoints B S hS Z = Subfunctor.range (yoneda.map i) := by
  have hwi : (BigFppfOver.toScheme B S hS).map i ≫ U.hom.hom = V.hom.hom :=
    congrArg (fun m ↦ m.hom) (Over.w i)
  refine le_antisymm ?_ ?_
  · intro T f hf
    obtain ⟨g, hg⟩ :=
      (factors_iff_exists_comp B S hS i e he _).1 ((mem_subschemePoints_iff B S hS f).1 hf)
    refine ⟨Over.homMk (⟨g⟩ : T.unop.left ⟶ V.left) ?_, ?_⟩
    · ext
      change g ≫ V.hom.hom = T.unop.hom.hom
      rw [← hwi, ← Category.assoc, hg]
      exact congrArg (fun m ↦ m.hom) (Over.w f)
    · apply Over.OverMorphism.ext
      ext
      exact hg
  · rintro T f ⟨h, rfl⟩
    refine (mem_subschemePoints_iff B S hS _).2
      ((factors_iff_exists_comp B S hS i e he _).2 ?_)
    exact ⟨(BigFppfOver.toScheme B S hS).map h,
      ((BigFppfOver.toScheme B S hS).map_comp h i).symm⟩

include he in
/-- The functor of points of a presented subscheme is an fppf sheaf. -/
theorem isSheaf_subschemePoints :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (subschemePoints B S hS Z).toFunctor := by
  have h₁ : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (mono_toScheme_map_of_presentation B S hS i e he)
  have h₂ : Mono (yoneda.map i) := inferInstance
  rw [subschemePoints_eq_range B S hS i e he]
  exact (Presheaf.isSheaf_of_iso_iff (asIso (Subfunctor.toRange (yoneda.map i)))).1
    (BigFppfOver.isSheaf_yoneda_obj B S hS V)

include he in
/-- Factoring through a presented subscheme is local for the fppf topology. -/
theorem mem_subschemePoints_of_sieveOfSection {T : BigFppfOver B S hS} (f : T ⟶ U)
    (hf : (subschemePoints B S hS Z).sieveOfSection (U := op T) f ∈
      BigFppfOver.topology B S hS T) :
    f ∈ (subschemePoints B S hS Z).obj (op T) :=
  ((Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1
      (BigFppfOver.isSheaf_yoneda_obj B S hS U))).1
    ((isSheaf_iff_isSheaf_of_type _ _).1
      (isSheaf_subschemePoints B S hS i e he))) _ f hf

end Presented

/-! ### Covering sieves generated by a single morphism -/

/-- A morphism of the site of schemes which is an fppf covering generates a covering sieve. -/
theorem sieve_generate_singleton_mem_topology_of_fppfPrecoverage {T' T : B.Schemes} (q : T' ⟶ T)
    (hq : Presieve.singleton (B.inclusion.map q) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj T)) :
    Sieve.generate (Presieve.singleton q) ∈ B.topology T := by
  have hE : IsFppfCovering (⟨T, PreZeroHypercover.singleton q⟩ : Covering B.Schemes) := by
    change (PreZeroHypercover.singleton q).presieve₀.map B.inclusion ∈
      Scheme.fppfPrecoverage (B.inclusion.obj T)
    simpa only [PreZeroHypercover.presieve₀_singleton, Presieve.map_singleton] using hq
  simpa [PreZeroHypercover.presieve₀_singleton] using B.generate_mem_topology _ hE

/-- A morphism of the big fppf site over `S` whose morphism of schemes is an fppf covering generates
a covering sieve. -/
theorem sieve_generate_singleton_mem_topology_over_of_fppfPrecoverage
    {T' T : BigFppfOver B S hS} (q : T' ⟶ T)
    (hq : Presieve.singleton (B.inclusion.map ((BigFppfOver.forget B S hS).map q)) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj ((BigFppfOver.forget B S hS).obj T))) :
    Sieve.generate (Presieve.singleton q) ∈ BigFppfOver.topology B S hS T := by
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (B.topology.overEquiv_symm_mem_over T _
      (sieve_generate_singleton_mem_topology_of_fppfPrecoverage B
        ((BigFppfOver.forget B S hS).map q) hq))
  intro W k hk
  have hk₀ : Sieve.generate
      (Presieve.singleton ((BigFppfOver.forget B S hS).map q)) k.left := by simpa using hk
  obtain ⟨Y, a₀, b₀, hb₀, hfac₀⟩ := hk₀
  cases hb₀
  refine ⟨T', Over.homMk a₀ ?_, q, Presieve.singleton.mk, Over.OverMorphism.ext hfac₀⟩
  rw [← Over.w q, ← Over.w k, ← hfac₀]
  exact (Category.assoc _ _ _).symm

/-- A surjective étale morphism of the big fppf site over `S` generates a covering sieve. -/
theorem sieve_generate_singleton_mem_topology_over {T' T : BigFppfOver B S hS} (q : T' ⟶ T)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    Sieve.generate (Presieve.singleton q) ∈ BigFppfOver.topology B S hS T := by
  refine sieve_generate_singleton_mem_topology_over_of_fppfPrecoverage B S hS q ?_
  refine Scheme.etalePrecoverage_le_fppfPrecoverage _ ?_
  have : Surjective ((BigFppfOver.toScheme B S hS).map q) := hqs
  exact (Scheme.singleton_mem_precoverage_iff (@Etale.{u} : MorphismProperty Scheme.{u})
    ((BigFppfOver.toScheme B S hS).map q)).2 ⟨Scheme.Hom.surjective _, hqe⟩

/-- A surjective flat morphism locally of finite presentation of the big fppf site over `S`
generates a covering sieve. -/
theorem sieve_generate_singleton_mem_topology_over_of_flat {T' T : BigFppfOver B S hS}
    (q : T' ⟶ T) (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q)) :
    Sieve.generate (Presieve.singleton q) ∈ BigFppfOver.topology B S hS T := by
  refine sieve_generate_singleton_mem_topology_over_of_fppfPrecoverage B S hS q ?_
  have : Surjective ((BigFppfOver.toScheme B S hS).map q) := hqs
  exact (Scheme.singleton_mem_precoverage_iff
    (@Flat.{u} ⊓ @LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    ((BigFppfOver.toScheme B S hS).map q)).2 ⟨Scheme.Hom.surjective _, hqf, hqp⟩

/-! ### The subspace given by a subscheme of a chart -/

section Invariant

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U : BigFppfOver B S hS}
    {φ : yoneda.obj U ⟶ X}

/-- The subfunctor of `X` given by a subscheme `Z` of a chart `U`: a section of `X` lies in it
exactly when all of its lifts to `U`, after an arbitrary base change, factor through `Z`. -/
def invariantSubspace (φ : yoneda.obj U ⟶ X)
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)) : Subfunctor X where
  obj T := {x | ∀ (T' : BigFppfOver B S hS) (g : T' ⟶ T.unop) (f : T' ⟶ U),
    φ.app (op T') f = X.map g.op x → f ∈ (subschemePoints B S hS Z).obj (op T')}
  map := by
    intro T T' i x hx T'' g f hf
    exact hx T'' (g ≫ i.unop) f (hf.trans (Functor.map_comp_apply X i g.op x).symm)

variable (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)

/-- The scheme $R = U ×_X U$ of a chart `φ : U ⟶ X`. -/
noncomputable abbrev atlasRelation : BigFppfOver B S hS := hs.rep.pullback φ

/-- The first projection of $U ×_X U$. -/
noncomputable abbrev atlasRelationTarget : atlasRelation B S hS hs ⟶ U :=
  yoneda.preimage (hs.rep.fst φ)

/-- The second projection of $U ×_X U$. -/
noncomputable abbrev atlasRelationSource : atlasRelation B S hS hs ⟶ U := hs.rep.snd φ

/-- A subscheme of `U` is invariant if its two pullbacks to $U ×_X U$ agree. -/
abbrev IsInvariantSubscheme (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U)) : Prop :=
  (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
      (atlasRelationTarget B S hS hs))).obj Z =
    (Subobject.pullback ((BigFppfOver.toScheme B S hS).map
      (atlasRelationSource B S hS hs))).obj Z

include hs in
/-- For an invariant subscheme `Z` of the chart, the preimage along the chart of the subfunctor
given by `Z` is the functor of points of `Z`. -/
theorem preimage_invariantSubspace (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hinv : IsInvariantSubscheme B S hS hs Z) :
    (invariantSubspace B S hS φ Z).preimage φ = subschemePoints B S hS Z := by
  refine le_antisymm (fun T f hf ↦ ?_) (fun T f hf ↦ ?_)
  · exact hf T.unop (𝟙 _) f (by simp)
  · intro T' g f' hcomm
    have hnat : φ.app (op T') (g ≫ f) = X.map g.op (φ.app T f) :=
      NatTrans.naturality_apply φ g.op f
    have hw : yoneda.map f' ≫ φ = yoneda.map (g ≫ f) ≫ φ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map,
        hcomm, ← hnat]
    have h1 : hs.rep.lift' f' (g ≫ f) hw ≫ atlasRelationTarget B S hS hs = f' :=
      hs.rep.lift'_fst _ _ _
    have h2 : hs.rep.lift' f' (g ≫ f) hw ≫ atlasRelationSource B S hS hs = g ≫ f :=
      hs.rep.lift'_snd _ _ _
    rw [mem_subschemePoints_iff, ← h1, Functor.map_comp,
      ← CategoryTheory.Limits.pullback_factors_iff, hinv,
      CategoryTheory.Limits.pullback_factors_iff, ← Functor.map_comp, h2, Functor.map_comp]
    exact Subobject.factors_of_factors_right _
      ((mem_subschemePoints_iff B S hS f).1 hf)

/-- A morphism `f : T ⟶ U` is a point of the preimage along `p` of a subfunctor exactly when
`yoneda.map f ≫ p` factors through the subfunctor. -/
theorem mem_preimage_iff {V : Subfunctor X} (p : yoneda.obj U ⟶ X)
    {T : BigFppfOver B S hS} (f : T ⟶ U) :
    f ∈ (V.preimage p).obj (op T) ↔
      ∃ χ : yoneda.obj T ⟶ V.toFunctor, χ ≫ V.ι = yoneda.map f ≫ p := by
  have h0 : yonedaEquiv (yoneda.map f ≫ p) = p.app (op T) f := by
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  rw [Subfunctor.preimage_obj, Set.mem_preimage, ← h0, Subfunctor.mem_obj_iff_exists]

/-- The preimage along `p : U ⟶ X` of a subfunctor with representable inclusion is the functor of
points of the base change. -/
theorem range_yoneda_snd_eq_preimage {V : Subfunctor X} (p : yoneda.obj U ⟶ X)
    (hVi : yoneda.relativelyRepresentable V.ι) :
    Subfunctor.range (yoneda.map (hVi.snd p)) = V.preimage p := by
  refine le_antisymm (fun T f hf ↦ ?_) (fun T f hf ↦ ?_)
  · obtain ⟨h, rfl⟩ := hf
    refine (mem_preimage_iff B S hS p _).2 ⟨yoneda.map h ≫ hVi.fst p, ?_⟩
    rw [Category.assoc, hVi.w p]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ p) (yoneda.map_comp h (hVi.snd p)).symm)
  · obtain ⟨χ, hχ⟩ := (mem_preimage_iff B S hS p f).1 hf
    exact ⟨hVi.lift χ f hχ, hVi.lift_snd χ f hχ⟩

/-- The base change of a representable morphism along `yoneda.map r ≫ p` is the base change along
`r` of its base change along `p`. -/
theorem exists_isPullback_snd_comp {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : G ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {A A' : BigFppfOver B S hS}
    (p : yoneda.obj A ⟶ X) (r : A' ⟶ A) (ψ : yoneda.obj A' ⟶ X)
    (hψ : yoneda.map r ≫ p = ψ) :
    ∃ l : hf.pullback ψ ⟶ hf.pullback p,
      IsPullback ((BigFppfOver.toScheme B S hS).map l)
        ((BigFppfOver.toScheme B S hS).map (hf.snd ψ))
        ((BigFppfOver.toScheme B S hS).map (hf.snd p))
        ((BigFppfOver.toScheme B S hS).map r) := by
  subst hψ
  have hw : hf.fst (yoneda.map r ≫ p) ≫ f =
      yoneda.map (hf.snd (yoneda.map r ≫ p) ≫ r) ≫ p := by
    rw [hf.w, Functor.map_comp, Category.assoc]
  have hlfst : yoneda.map (hf.lift (hf.fst (yoneda.map r ≫ p))
      (hf.snd (yoneda.map r ≫ p) ≫ r) hw) ≫ hf.fst p =
      hf.fst (yoneda.map r ≫ p) := hf.lift_fst _ _ _
  have hlsnd : hf.lift (hf.fst (yoneda.map r ≫ p))
      (hf.snd (yoneda.map r ≫ p) ≫ r) hw ≫ hf.snd p =
      hf.snd (yoneda.map r ≫ p) ≫ r := hf.lift_snd _ _ _
  have hsqp : IsPullback (yoneda.map (hf.lift (hf.fst (yoneda.map r ≫ p))
        (hf.snd (yoneda.map r ≫ p) ≫ r) hw))
      (yoneda.map (hf.snd (yoneda.map r ≫ p)))
      (yoneda.map (hf.snd p)) (yoneda.map r) := by
    refine IsPullback.of_right ?_ ?_ (hf.isPullback p)
    · rw [hlfst]; exact hf.isPullback (yoneda.map r ≫ p)
    · rw [← Functor.map_comp, ← Functor.map_comp, hlsnd]
  exact ⟨_, ((IsPullback.of_map_of_faithful yoneda hsqp)).map (BigFppfOver.toScheme B S hS)⟩

/-- The pullback along `r : R ⟶ U` of the base change of a subfunctor along `p : U ⟶ X` is its base
change along the composite. -/
theorem pullback_obj_mk_snd {V : Subfunctor X} (p : yoneda.obj U ⟶ X)
    (hVi : yoneda.relativelyRepresentable V.ι)
    {R : BigFppfOver B S hS} (r : R ⟶ U) (ψ : yoneda.obj R ⟶ X)
    (hψ : yoneda.map r ≫ p = ψ)
    [Mono ((BigFppfOver.toScheme B S hS).map (hVi.snd p))]
    [Mono ((BigFppfOver.toScheme B S hS).map (hVi.snd ψ))] :
    (Subobject.pullback ((BigFppfOver.toScheme B S hS).map r)).obj
        (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hVi.snd p)))
      = Subobject.mk ((BigFppfOver.toScheme B S hS).map (hVi.snd ψ)) :=
  Subobject.pullback_obj_mk (exists_isPullback_snd_comp B S hS hVi p r ψ hψ).choose_spec

/-- A property stable under base change passes from the base change of a representable morphism
along `p` to its base change along `yoneda.map r ≫ p`. -/
theorem property_snd_comp {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : G ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {A A' : BigFppfOver B S hS}
    (p : yoneda.obj A ⟶ X) (r : A' ⟶ A) (ψ : yoneda.obj A' ⟶ X)
    (hψ : yoneda.map r ≫ p = ψ)
    (hPp : P ((BigFppfOver.toScheme B S hS).map (hf.snd p))) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd ψ)) :=
  MorphismProperty.of_isPullback
    (exists_isPullback_snd_comp B S hS hf p r ψ hψ).choose_spec hPp

/-- The chosen base change of a representable morphism has the same properties, among those stable
under isomorphism, as any other base change. -/
theorem property_snd_of_isPullback {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : G ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {A V : BigFppfOver B S hS}
    {p : yoneda.obj A ⟶ X} {i : V ⟶ A} {k : yoneda.obj V ⟶ G}
    (hsq : IsPullback k (yoneda.map i) f p)
    (hPi : P ((BigFppfOver.toScheme B S hS).map i)) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd p)) := by
  have hmap : yoneda.map (yoneda.preimage
      (hsq.isoIsPullback _ _ (hf.isPullback p)).hom) ≫ yoneda.map (hf.snd p) =
      yoneda.map i := by
    rw [yoneda.map_preimage]
    exact hsq.isoIsPullback_hom_snd _ _ (hf.isPullback p)
  have hcomp : yoneda.preimage (hsq.isoIsPullback _ _ (hf.isPullback p)).hom ≫ hf.snd p = i :=
    yoneda.map_injective (by rw [Functor.map_comp]; exact hmap)
  have hiso : IsIso (yoneda.map (yoneda.preimage
      (hsq.isoIsPullback _ _ (hf.isPullback p)).hom)) := by
    rw [yoneda.map_preimage]; infer_instance
  have hiso' : IsIso (yoneda.preimage (hsq.isoIsPullback _ _ (hf.isPullback p)).hom) :=
    isIso_of_reflects_iso _ yoneda
  rw [← hcomp, Functor.map_comp] at hPi
  exact (MorphismProperty.cancel_left_of_respectsIso P _ _).1 hPi

/-- The subfunctor of an fppf sheaf given by an immersed subscheme of a chart is an fppf sheaf. -/
theorem isSheaf_invariantSubspace
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hZ : AlgebraicGeometry.IsImmersion Z.arrow) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS)
      (invariantSubspace B S hS φ Z).toFunctor := by
  obtain ⟨V, i, e, he⟩ := exists_presentation B S hS Z hZ
  rw [isSheaf_iff_isSheaf_of_type,
    Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 hX)]
  intro T x hx T' g f hcomm
  refine mem_subschemePoints_of_sieveOfSection B S hS i e he f
    ((BigFppfOver.topology B S hS).superset_covering ?_
      ((BigFppfOver.topology B S hS).pullback_stable g hx))
  intro W k hk
  refine hk W (𝟙 W) (k ≫ f) ?_
  rw [op_id, Functor.map_id_apply, op_comp, Functor.map_comp_apply, ← hcomm]
  exact NatTrans.naturality_apply φ k.op f

variable (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) φ)

include hs in
/-- Let `i : V ⟶ U` present an invariant subscheme `Z` of the chart `φ : U ⟶ X`.  Then `yoneda.map
i` is the base change along `φ` of the inclusion of the subfunctor given by `Z`. -/
theorem exists_isPullback_yoneda_presentation
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hinv : IsInvariantSubscheme B S hS hs Z) {V : BigFppfOver B S hS} (i : V ⟶ U)
    (e : (BigFppfOver.toScheme B S hS).obj V ≅ (Z : Scheme.{u}))
    (hei : e.hom ≫ Z.arrow = (BigFppfOver.toScheme B S hS).map i) :
    ∃ k : yoneda.obj V ⟶ (invariantSubspace B S hS φ Z).toFunctor,
      IsPullback k (yoneda.map i) (invariantSubspace B S hS φ Z).ι φ := by
  have : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map
    (mono_toScheme_map_of_presentation B S hS i e hei)
  exact Subfunctor.exists_isPullback_of_range_eq_preimage
    ((subschemePoints_eq_range B S hS i e hei).symm.trans
      (preimage_invariantSubspace B S hS hs Z hinv).symm)

include hs he in
/-- Let `P` be a property of morphisms of schemes which satisfies effective descent along surjective
étale morphisms, and `Z` an invariant immersed subscheme of a surjective étale chart of `X` whose
inclusion has `P`.  The subfunctor given by `Z` is an algebraic space, and its inclusion into `X` is
representable with `P`. -/
@[stacks 07TW "the subspace of an invariant subscheme"]
theorem isAlgebraicSpace_and_presheaf_invariantSubspace
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hdesc : IsEffectiveDescentAlongSurjectiveEtale B S hS P)
    (hX : IsAlgebraicSpace B S hS X)
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hZ : AlgebraicGeometry.IsImmersion Z.arrow) (hPZ : P Z.arrow)
    (hinv : IsInvariantSubscheme B S hS hs Z) :
    IsAlgebraicSpace B S hS (invariantSubspace B S hS φ Z).toFunctor ∧
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
        (invariantSubspace B S hS φ Z).ι := by
  have hRI : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hRI' : (MorphismProperty.presheaf
      (P.inverseImage (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
      (P.inverseImage (BigFppfOver.toScheme B S hS))).respectsIso
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS Z hZ
  obtain ⟨k, h₂⟩ := exists_isPullback_yoneda_presentation B S hS hs Z hinv i e hei
  have hPι : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map i) :=
    presheaf_yoneda_map_of_inverseImage B S hS inferInstance _
      ((property_toScheme_map_iff_of_presentation B S hS i e hei P).2 hPZ)
  have hV : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (Limits.pullback.snd (invariantSubspace B S hS φ Z).ι φ) := by
    refine (MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (h₂.isoIsPullback _ _
        (IsPullback.of_hasPullback (invariantSubspace B S hS φ Z).ι φ)) (Iso.refl _) ?_)).1 hPι
    simp
  exact isAlgebraicSpace_and_presheaf_of_surjectiveEtaleChart_of_descent hdesc
    (isSheaf_invariantSubspace B S hS hX.isSheaf Z hZ) hX hs he hV

/-- A property of morphisms of schemes that is local on the target for the fpqc topology holds for
the base change of a representable morphism along `p` if it holds after a further surjective étale
base change. -/
theorem property_snd_of_surjective_of_etale
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : G ⟶ X}
    (hf : yoneda.relativelyRepresentable f) {A A' : BigFppfOver B S hS}
    (p : yoneda.obj A ⟶ X) (r : A' ⟶ A)
    (hrs : Surjective ((BigFppfOver.toScheme B S hS).map r))
    (hre : Etale ((BigFppfOver.toScheme B S hS).map r))
    (h : P ((BigFppfOver.toScheme B S hS).map (hf.snd (yoneda.map r ≫ p)))) :
    P ((BigFppfOver.toScheme B S hS).map (hf.snd p)) := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : P.IsLocalAtTarget Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  obtain ⟨l, hsq⟩ := exists_isPullback_snd_comp B S hS hf p r _ rfl
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
    (Scheme.Hom.singleton_mem_fppfPrecoverage ((BigFppfOver.toScheme B S hS).map r)) ?_
  intro Y g' _ hg'
  cases hg'
  rw [← hsq.isoPullback_inv_snd]
  exact (MorphismProperty.cancel_left_of_respectsIso P hsq.isoPullback.inv _).2 h

include hs he in
/-- Let `P` be a property of morphisms of schemes that is local on the target for the fpqc topology,
and `Z` an invariant immersed subscheme of a surjective étale chart of `X` whose inclusion has `P`.
If the inclusion of the subfunctor given by `Z` is representable, then it has `P`. -/
theorem presheaf_invariantSubspace_of_isLocalAtTarget
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsLocalAtTarget Scheme.fpqcPrecoverage]
    (Z : Subobject ((BigFppfOver.toScheme B S hS).obj U))
    (hZ : AlgebraicGeometry.IsImmersion Z.arrow) (hPZ : P Z.arrow)
    (hinv : IsInvariantSubscheme B S hS hs Z)
    (hrep : yoneda.relativelyRepresentable (invariantSubspace B S hS φ Z).ι) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      (invariantSubspace B S hS φ Z).ι := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  obtain ⟨V, i, e, hei⟩ := exists_presentation B S hS Z hZ
  obtain ⟨k, h₂⟩ := exists_isPullback_yoneda_presentation B S hS hs Z hinv i e hei
  have hPφ : P ((BigFppfOver.toScheme B S hS).map (hrep.snd φ)) :=
    property_snd_of_isPullback B S hS hrep h₂
      ((property_toScheme_map_iff_of_presentation B S hS i e hei P).2 hPZ)
  refine MorphismProperty.relative_of_snd hrep fun a g ↦
    property_snd_of_surjective_of_etale B S hS hrep g (hs.rep.snd g) (hs.property_snd g)
      (he.property_snd g)
      (property_snd_comp B S hS hrep φ (yoneda.preimage (hs.rep.fst g)) _ ?_ hPφ)
  rw [yoneda.map_preimage]
  exact hs.rep.w g

/-- An immersed subscheme of a chart is determined by its functor of points. -/
theorem subschemePoints_injective {Z₁ Z₂ : Subobject ((BigFppfOver.toScheme B S hS).obj U)}
    (hZ₁ : AlgebraicGeometry.IsImmersion Z₁.arrow)
    (hZ₂ : AlgebraicGeometry.IsImmersion Z₂.arrow)
    (h : subschemePoints B S hS Z₁ = subschemePoints B S hS Z₂) : Z₁ = Z₂ := by
  have key : ∀ (Y₁ Y₂ : Subobject ((BigFppfOver.toScheme B S hS).obj U))
      (hY₁ : AlgebraicGeometry.IsImmersion Y₁.arrow),
      subschemePoints B S hS Y₁ ≤ subschemePoints B S hS Y₂ → Y₁ ≤ Y₂ := by
    intro Y₁ Y₂ hY₁ hle
    refine Subobject.le_of_factors ?_
    have h₁ : subschemeι B S hS Y₁ hY₁ ∈
        (subschemePoints B S hS Y₁).obj (op (subschemeObject B S hS Y₁ hY₁)) :=
      (mem_subschemePoints_iff B S hS _).2 (Subobject.factors_self Y₁)
    exact (mem_subschemePoints_iff B S hS _).1 (hle _ h₁)
  exact le_antisymm (key _ _ hZ₁ h.le) (key _ _ hZ₂ h.ge)

/-- The subobject given by a monomorphism of the site has the same properties, among those stable
under isomorphism, as the monomorphism. -/
private theorem property_mk_arrow_iff {V U : BigFppfOver B S hS} {i : V ⟶ U}
    [Mono ((BigFppfOver.toScheme B S hS).map i)] (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] :
    P ((BigFppfOver.toScheme B S hS).map i) ↔
      P (Subobject.mk ((BigFppfOver.toScheme B S hS).map i)).arrow :=
  property_toScheme_map_iff_of_presentation B S hS i
    (Subobject.underlyingIso ((BigFppfOver.toScheme B S hS).map i)).symm
    (Subobject.underlyingIso_arrow ((BigFppfOver.toScheme B S hS).map i)) P

/-- The subobject given by a monomorphism of the site is an immersion exactly when the monomorphism
is. -/
private theorem isImmersion_mk_arrow_iff {V U : BigFppfOver B S hS} {i : V ⟶ U}
    [Mono ((BigFppfOver.toScheme B S hS).map i)] :
    AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map i) ↔
      AlgebraicGeometry.IsImmersion (Subobject.mk ((BigFppfOver.toScheme B S hS).map i)).arrow :=
  haveI : MorphismProperty.RespectsIso (@AlgebraicGeometry.IsImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  property_mk_arrow_iff B S hS (@AlgebraicGeometry.IsImmersion.{u})

/-- The functor of points of the base change along `p : U ⟶ X` of a subfunctor with representable
inclusion is its preimage. -/
private theorem subschemePoints_mk_snd {V : Subfunctor X} (p : yoneda.obj U ⟶ X)
    (hVi : yoneda.relativelyRepresentable V.ι)
    [Mono ((BigFppfOver.toScheme B S hS).map (hVi.snd p))] :
    subschemePoints B S hS (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hVi.snd p))) =
      V.preimage p := by
  rw [subschemePoints_eq_range B S hS _
    (Subobject.underlyingIso ((BigFppfOver.toScheme B S hS).map (hVi.snd p))).symm
    (Subobject.underlyingIso_arrow ((BigFppfOver.toScheme B S hS).map (hVi.snd p)))]
  exact range_yoneda_snd_eq_preimage B S hS p hVi

include hs in
/-- The two projections of $U ×_X U$ have the same composite with the chart. -/
theorem yoneda_map_atlasRelationSource_comp :
    yoneda.map (atlasRelationSource B S hS hs) ≫ φ =
      yoneda.map (atlasRelationTarget B S hS hs) ≫ φ := by
  rw [show yoneda.map (atlasRelationTarget B S hS hs) = hs.rep.fst φ from
    yoneda.map_preimage _]
  exact (hs.rep.w φ).symm

include hs he in
/-- Let `φ : U ⟶ X` be a surjective étale chart of an fppf sheaf `X` and `W` a subsheaf of `X`. A
section of `X` lies in `W` if all its restrictions which lift to `U` do. -/
private theorem mem_of_forall_lift_mem (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    {W : Subfunctor X} (hW : Presheaf.IsSheaf (BigFppfOver.topology B S hS) W.toFunctor)
    {T : (BigFppfOver B S hS)ᵒᵖ} (x : X.obj T)
    (h : ∀ (T' : BigFppfOver B S hS) (g : T' ⟶ T.unop) (f : T' ⟶ U),
      φ.app (op T') f = X.map g.op x → X.map g.op x ∈ W.obj (op T')) : x ∈ W.obj T := by
  have h1 : yonedaEquiv (yoneda.map (yoneda.preimage (hs.rep.fst (yonedaEquiv.symm x))) ≫ φ) =
      φ.app (op (hs.rep.pullback (yonedaEquiv.symm x)))
        (yoneda.preimage (hs.rep.fst (yonedaEquiv.symm x))) := by
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  have h2 : yoneda.map (yoneda.preimage (hs.rep.fst (yonedaEquiv.symm x))) ≫ φ =
      yoneda.map (hs.rep.snd (yonedaEquiv.symm x)) ≫ yonedaEquiv.symm x := by
    rw [yoneda.map_preimage]
    exact hs.rep.w _
  have hmem := h _ (hs.rep.snd (yonedaEquiv.symm x))
    (yoneda.preimage (hs.rep.fst (yonedaEquiv.symm x)))
    (by rw [← h1, h2, ← yonedaEquiv_naturality, Equiv.apply_symm_apply])
  refine ((Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).1 hX)).1
    ((isSheaf_iff_isSheaf_of_type _ _).1 hW)) T x ?_
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (sieve_generate_singleton_mem_topology_over B S hS
      (hs.rep.snd (yonedaEquiv.symm x)) (hs.property_snd _) (he.property_snd _))
  rintro V k ⟨Y, a, b, hb, hfac⟩
  cases hb
  change X.map k.op x ∈ W.obj (op V)
  rw [← hfac, op_comp, Functor.map_comp_apply]
  exact W.map a.op hmem

include hs he in
/-- A locally closed subspace of `X` is given by its base change to a surjective étale chart. -/
private theorem invariantSubspace_mk_snd (hX : IsAlgebraicSpace B S hS X)
    {W : Subfunctor X} (hW : IsLocallyClosedSubspace B S hS W)
    [Mono ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd φ))] :
    invariantSubspace B S hS φ
      (Subobject.mk ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd φ))) = W := by
  refine le_antisymm (fun T x hx ↦ mem_of_forall_lift_mem B S hS hs he hX.isSheaf hW.1.isSheaf x
    fun T' g f hcomm ↦ ?_) (fun T x hx T' g f hcomm ↦ ?_)
  · have h := hx T' g f hcomm
    rwa [subschemePoints_mk_snd B S hS φ hW.2.rep, Subfunctor.preimage_obj, Set.mem_preimage,
      hcomm] at h
  · rw [subschemePoints_mk_snd B S hS φ hW.2.rep, Subfunctor.preimage_obj, Set.mem_preimage, hcomm]
    exact W.map g.op hx

include hs he in
/-- Every locally closed subspace of `X` is given by an invariant immersed subscheme of a surjective
étale chart, its base change to the chart. -/
theorem exists_invariantSubspace_eq (hX : IsAlgebraicSpace B S hS X)
    (W : Subfunctor X) (hW : IsLocallyClosedSubspace B S hS W) :
    ∃ Z : Subobject ((BigFppfOver.toScheme B S hS).obj U),
      (AlgebraicGeometry.IsImmersion Z.arrow ∧ IsInvariantSubscheme B S hS hs Z) ∧
        invariantSubspace B S hS φ Z = W := by
  have him : AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd φ)) := hW.2.property_snd φ
  have himψ : AlgebraicGeometry.IsImmersion ((BigFppfOver.toScheme B S hS).map
      (hW.2.rep.snd (yoneda.map (atlasRelationTarget B S hS hs) ≫ φ))) :=
    hW.2.property_snd _
  have hmono : Mono ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd φ)) := inferInstance
  have hmonoψ : Mono ((BigFppfOver.toScheme B S hS).map
      (hW.2.rep.snd (yoneda.map (atlasRelationTarget B S hS hs) ≫ φ))) := inferInstance
  exact ⟨Subobject.mk ((BigFppfOver.toScheme B S hS).map (hW.2.rep.snd φ)),
    ⟨(isImmersion_mk_arrow_iff B S hS).1 him,
      (pullback_obj_mk_snd B S hS φ hW.2.rep (atlasRelationTarget B S hS hs) _ rfl).trans
        (pullback_obj_mk_snd B S hS φ hW.2.rep (atlasRelationSource B S hS hs) _
          (yoneda_map_atlasRelationSource_comp B S hS hs)).symm⟩,
    invariantSubspace_mk_snd B S hS hs he hX hW⟩

end Invariant

end AlgebraicGeometry.Space

end
