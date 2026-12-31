/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuotientSheafAlgebraic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# The fibre products of the quotient of a scheme by an étale equivalence relation

Let `j : R ⟶ U ×_S U` be an étale equivalence relation on an object `U` of the big fppf site of a
scheme `S`, with quotient sheaf `U/R`.  For points `x`, `y` of `U` over an object `a` of the site,
the fibre product of `a` and `U` over `U/R` is `R ×_U a`, and that of `a` and the diagonal of `U/R`
is `R ×_{U ×_S U} a`.  Hence the diagonal of `U/R` is representable if monomorphisms locally of
finite type descend along fppf coverings.

## Main definitions

* `AlgebraicGeometry.Space.IsEffectiveDescentAlongCoveringSieve`: effective descent of
  representable morphisms with a given property along the covering sieves of the site.

## Main results

* `AlgebraicGeometry.Space.exists_isPullback_quotientChart`: the fibre product of `a` and `U` over
  `U/R`.
* `AlgebraicGeometry.Space.exists_isPullback_diag_quotientSheaf`: the fibre product of `a` and the
  diagonal of `U/R`.
* `AlgebraicGeometry.Space.relativelyRepresentable_diag_quotientSheaf`: the diagonal of `U/R` is
  representable.

## References

* [Stacks Project, Tag 0265](https://stacks.math.columbia.edu/tag/0265)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Groupoids

open AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The target map of an étale equivalence relation is surjective. -/
theorem surjective_target {R U : Over S} (j : PreRelation R U)
    [IsEtaleEquivalenceRelation j] : AlgebraicGeometry.Surjective j.target.left := by
  obtain ⟨⟨e⟩⟩ := (inferInstance : IsEquivalenceRelation j.target j.source)
  have h : e.r.left ≫ j.target.left = 𝟙 _ := by
    rw [← Over.comp_left, e.reflexivity₁, Over.id_left]
  exact ⟨fun y ↦ ⟨e.r.left y, by rw [← Scheme.Hom.comp_apply, h]; simp⟩⟩

end DCAG.Groupoids

namespace AlgebraicGeometry

/-- A scheme over `S` that belongs to a big fppf site is an object of the big fppf site of `S`. -/
theorem BigFppfOver.exists_post_inclusion_obj_eq {B : BigFppfSite.{u}} {S : Scheme.{u}}
    (hS : B.Contains S) (Z : Over S) (hZ : B.Contains Z.left) :
    ∃ Z' : BigFppfOver B S hS, (Over.post B.inclusion).obj Z' = Z :=
  ⟨siteObject B S hS hZ Z.hom, rfl⟩

namespace Space

open DCAG.Groupoids Opposite

/-! ### Fibre products over the quotient sheaf -/

/-- Let `j` be an étale equivalence relation on an object `U` of the big fppf site of `S`, and
`x : c ⟶ U`. The fibre product of `U` and `c` over the quotient sheaf is represented by an object
`d` of the site.  The projection `d ⟶ c` is the base change of the target map of `j` along `x`; it
is surjective, étale, locally quasi-finite and locally of finite type. -/
theorem exists_isPullback_quotientChart
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS)
    {R : Over S}
    (j : PreRelation R ((Over.post B.inclusion).obj U))
    [IsEtaleEquivalenceRelation j]
    (c : BigFppfOver B S hS) (x : c ⟶ U) :
    ∃ (d : BigFppfOver B S hS) (p₁ : d ⟶ U) (p₂ : d ⟶ c),
      IsPullback (yoneda.map p₁) (yoneda.map p₂)
        (quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j)
        (yoneda.map x ≫
          quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j) ∧
      (∃ t, IsPullback t ((BigFppfOver.toScheme B S hS).map p₂) j.target.left
        ((Over.post B.inclusion).map x).left) ∧
      AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map p₂) ∧
      Etale ((BigFppfOver.toScheme B S hS).map p₂) ∧
      LocallyQuasiFinite ((BigFppfOver.toScheme B S hS).map p₂) ∧
      LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map p₂) := by
  have hmono : Mono j := mono_of_isEtaleEquivalenceRelation j
  obtain ⟨R, rfl⟩ := BigFppfOver.exists_post_inclusion_obj_eq hS R
    (contains_left_of_isEtaleEquivalenceRelation B S hS U j)
  obtain ⟨t, ht⟩ := (Over.post B.inclusion).map_surjective j.target
  obtain ⟨s, hs⟩ := (Over.post B.inclusion).map_surjective j.source
  have hj := isPullback_quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) j
    (isPreEquivalenceRelation_of_isEtaleEquivalenceRelation j) ht hs
  have hd := (IsPullback.of_hasPullback t x).flip
  have h : IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst t x))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd t x)) j.target.left
      ((Over.post B.inclusion).map x).left := by
    rw [← ht]
    exact hd.flip.map (BigFppfOver.toScheme B S hS)
  have := surjective_target j
  have := (locallyQuasiFinite_of_etale j.target.left).2
  refine ⟨pullback t x, pullback.fst t x ≫ s, pullback.snd t x, ?_, ⟨_, h⟩,
    MorphismProperty.of_isPullback (P := @Surjective) h inferInstance,
    MorphismProperty.of_isPullback (P := @Etale) h inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyQuasiFinite) h inferInstance,
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) h inferInstance⟩
  rw [yoneda.map_comp]
  exact ((hd.map yoneda).paste_vert hj).flip

/-- Let `(t, s)` be the kernel pair of `π : U ⟶ Q`, and let `x`, `y` be two points of `U` over `a`.
If `p : d ⟶ a` is a monomorphism through which exactly those `T ⟶ a` factor over which `(x, y)`
comes from the kernel pair, then `h_d` is the fibre product of `h_a` and the diagonal of `Q`. -/
private theorem isPullback_diag_of_isPullback {C : Type*} [Category.{u} C] {Q : Cᵒᵖ ⥤ Type u}
    {R U a d : C} {t s : R ⟶ U} {π : yoneda.obj U ⟶ Q}
    (h : IsPullback (yoneda.map t) (yoneda.map s) π π) {x y : a ⟶ U} {p : d ⟶ a} [Mono p]
    {q : d ⟶ R} (ht : q ≫ t = p ≫ x) (hs : q ≫ s = p ≫ y)
    (hd : ∀ ⦃T : C⦄ (b : T ⟶ a) (r : T ⟶ R), r ≫ t = b ≫ x → r ≫ s = b ≫ y → ∃ l, l ≫ p = b) :
    IsPullback (yoneda.map (p ≫ x) ≫ π) (yoneda.map p) (diag Q)
      (prod.lift (yoneda.map x ≫ π) (yoneda.map y ≫ π)) := by
  refine .of_forall_yoneda (prod.hom_ext ?_ ?_) fun T a' b hab ↦ ?_
  · simp
  · simp only [Category.assoc, prod.lift_snd, Category.comp_id]
    rw [← ht, ← Functor.map_comp_assoc, ← hs, Functor.map_comp_assoc, Functor.map_comp_assoc, h.w]
  obtain ⟨b, rfl⟩ := yoneda.map_surjective b
  have h₁ : a' = yoneda.map b ≫ yoneda.map x ≫ π := by simpa using congrArg (· ≫ prod.fst) hab
  have h₂ : a' = yoneda.map b ≫ yoneda.map y ≫ π := by simpa using congrArg (· ≫ prod.snd) hab
  obtain ⟨r, hr, hr'⟩ := h.exists_lift (yoneda.map (b ≫ x)) (yoneda.map (b ≫ y)) (by
    rw [Functor.map_comp_assoc, ← h₁, h₂, Functor.map_comp_assoc])
  obtain ⟨r, rfl⟩ := yoneda.map_surjective r
  rw [← Functor.map_comp] at hr hr'
  obtain ⟨l, rfl⟩ := hd b r (yoneda.map_injective hr) (yoneda.map_injective hr')
  refine ⟨yoneda.map l, ⟨?_, (Functor.map_comp _ _ _).symm⟩, fun m hm ↦ ?_⟩
  · rw [h₁, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  · exact (cancel_mono (yoneda.map p)).1 (hm.2.trans (Functor.map_comp _ _ _))

/-- Let `j : R ⟶ U ×_S U` be an étale equivalence relation on an object `U` of the big fppf site of
`S`, and `x`, `y : a ⟶ U`.  The fibre product of `a` and the diagonal of the quotient sheaf is
represented by an object `d` of the site.  The projection `d ⟶ a` is the base change of `j` along
`(x, y)`. -/
theorem exists_isPullback_diag_quotientSheaf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS)
    {R : Over S}
    (j : PreRelation R ((Over.post B.inclusion).obj U))
    [IsEtaleEquivalenceRelation j]
    (a : BigFppfOver B S hS) (x y : a ⟶ U) :
    ∃ (d : BigFppfOver B S hS) (p : d ⟶ a),
      IsPullback (yoneda.map (p ≫ x) ≫
          quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j)
        (yoneda.map p)
        (diag (quotientSheaf (BigFppfOver.topology B S hS) (Over.post B.inclusion) j).obj)
        (prod.lift
          (yoneda.map x ≫
            quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j)
          (yoneda.map y ≫
            quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) U j)) ∧
      ∃ q, IsPullback q ((BigFppfOver.toScheme B S hS).map p) j.left
        (prod.lift ((Over.post B.inclusion).map x) ((Over.post B.inclusion).map y)).left := by
  have hmono : Mono j := mono_of_isEtaleEquivalenceRelation j
  obtain ⟨R, rfl⟩ := BigFppfOver.exists_post_inclusion_obj_eq hS R
    (contains_left_of_isEtaleEquivalenceRelation B S hS U j)
  obtain ⟨t, ht⟩ := (Over.post B.inclusion).map_surjective j.target
  obtain ⟨s, hs⟩ := (Over.post B.inclusion).map_surjective j.source
  have hj := isPullback_quotientChart (BigFppfOver.topology B S hS) (Over.post B.inclusion) j
    (isPreEquivalenceRelation_of_isEtaleEquivalenceRelation j) ht hs
  let xy := prod.lift ((Over.post B.inclusion).map x) ((Over.post B.inclusion).map y)
  obtain ⟨D, q, p, h⟩ : ∃ (D : Over S) (q : D ⟶ _) (p : D ⟶ _), IsPullback q p j xy :=
    ⟨_, _, _, .of_hasPullback j xy⟩
  have hp : Mono p := (MorphismProperty.monomorphisms _).of_isPullback h hmono
  obtain ⟨d, rfl⟩ := BigFppfOver.exists_post_inclusion_obj_eq hS D
    (B.contains_of_mono p.left a.left.2)
  obtain ⟨p, rfl⟩ := (Over.post B.inclusion).map_surjective p
  obtain ⟨q, rfl⟩ := (Over.post B.inclusion).map_surjective q
  have : Mono p := (Over.post B.inclusion).mono_of_mono_map hp
  refine ⟨d, p, isPullback_diag_of_isPullback hj (q := q) ?_ ?_ fun T b r hr hr' ↦ ?_, _,
    h.map (Over.forget S)⟩
  · refine (Over.post B.inclusion).map_injective ?_
    simpa only [xy, Functor.map_comp, ht, Category.assoc, prod.lift_fst] using h.w =≫ prod.fst
  · refine (Over.post B.inclusion).map_injective ?_
    simpa only [xy, Functor.map_comp, hs, Category.assoc, prod.lift_snd] using h.w =≫ prod.snd
  · obtain ⟨l, -, hl⟩ := h.exists_lift ((Over.post B.inclusion).map r)
      ((Over.post B.inclusion).map b) (prod.hom_ext
        (by simpa only [xy, Category.assoc, prod.lift_fst, Functor.map_comp, ht] using
          congrArg (Over.post B.inclusion).map hr)
        (by simpa only [xy, Category.assoc, prod.lift_snd, Functor.map_comp, hs] using
          congrArg (Over.post B.inclusion).map hr'))
    obtain ⟨l, rfl⟩ := (Over.post B.inclusion).map_surjective l
    exact ⟨l, (Over.post B.inclusion).map_injective ((Functor.map_comp _ _ _).trans hl)⟩

/-! ### Effective descent and the diagonal of the quotient sheaf -/

/-- *Effective descent along the covering sieves* of the big fppf site of `S` for morphisms with
property `P`. Let `f : X ⟶ Y` be a morphism of sheaves, `h : h_a ⟶ Y`, and `T` a covering sieve of
`a`.  If for every arrow `b ⟶ a` of `T` the base change of `f` to `h_b` is representable with `P`,
then so is the base change of `f` to `h_a` ([Stacks, Tag 02W8]). -/
def IsEffectiveDescentAlongCoveringSieve (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ ⦃X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : X ⟶ Y),
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) X →
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y →
    ∀ ⦃a : BigFppfOver B S hS⦄ (h : yoneda.obj a ⟶ Y) (T : Sieve a),
      T ∈ BigFppfOver.topology B S hS a →
      (∀ ⦃b : BigFppfOver B S hS⦄ (q : b ⟶ a), T q →
        (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
          (pullback.snd f (yoneda.map q ≫ h))) →
      (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h)

/-- A base change of a morphism of presheaves that is represented by a morphism with a property `P`
stable under base change is representable with `P`. -/
theorem presheaf_pullback_snd_of_isPullback {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y} {a d : BigFppfOver B S hS}
    {k : yoneda.obj a ⟶ Y} {p₁ : yoneda.obj d ⟶ X} {p₂ : d ⟶ a}
    (sq : IsPullback p₁ (yoneda.map p₂) f k)
    (h : P ((BigFppfOver.toScheme B S hS).map p₂)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f k) := by
  have := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (P.inverseImage (BigFppfOver.toScheme B S hS))
  rw [← sq.isoPullback_inv_snd]
  exact MorphismProperty.RespectsIso.precomp _ sq.isoPullback.inv (yoneda.map p₂)
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P p₂).2 h)

/-- Let `x` be a point of `U` over `b` whose image under `f : h_U ⟶ Y` is the restriction of
`h : h_a ⟶ Y` along `q : b ⟶ a`.  Then `h` restricted along `q` is `x` followed by `f`. -/
theorem yoneda_map_comp_eq_of_app_eq_map {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {U a b : BigFppfOver B S hS} {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : yoneda.obj U ⟶ Y) (q : b ⟶ a) (h : yoneda.obj a ⟶ Y) {x : b ⟶ U}
    (hx : f.app (op b) x = Y.map q.op (yonedaEquiv h)) :
    yoneda.map q ≫ h = yoneda.map x ≫ f := by
  apply yonedaEquiv.injective
  rw [← yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact hx.symm

/-- The diagonal of the quotient sheaf of an étale equivalence relation on an object of the big
fppf site of `S` is representable, if monomorphisms locally of finite type descend effectively
along the covering sieves of the site. -/
theorem relativelyRepresentable_diag_quotientSheaf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (U : BigFppfOver B S hS)
    {R : Over S}
    (j : PreRelation R ((Over.post B.inclusion).obj U))
    [IsEtaleEquivalenceRelation j]
    (hdesc : IsEffectiveDescentAlongCoveringSieve B S hS
      (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)) :
    yoneda.relativelyRepresentable
      (diag (quotientSheaf (BigFppfOver.topology B S hS)
        (Over.post B.inclusion) j).obj) := by
  let J := BigFppfOver.topology B S hS
  let π := quotientChart J (Over.post B.inclusion) U j
  let Q := quotientSheaf J (Over.post B.inclusion) j
  have : (MorphismProperty.monomorphisms Scheme.{u} ⊓
      @LocallyOfFiniteType).IsStableUnderBaseChange := .inf
  have := MorphismProperty.RespectsIso.inverseImage
    (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType)
    (BigFppfOver.toScheme B S hS)
  have : Presheaf.IsLocallySurjective J π := isLocallySurjective_quotientChart _ _ _ _
  refine ((MorphismProperty.presheaf_iff_forall_presheaf_pullback_snd _ _).2 fun a h ↦
    hdesc (diag Q.obj) Q.property (Sheaf.isSheaf_prod Q Q) h
      (Presheaf.imageSieve π (yonedaEquiv (h ≫ prod.fst)) ⊓
        Presheaf.imageSieve π (yonedaEquiv (h ≫ prod.snd)))
      (J.intersection_covering (Presheaf.imageSieve_mem _ _ _) (Presheaf.imageSieve_mem _ _ _))
      ?_).rep
  rintro b q ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  have hq : yoneda.map q ≫ h = prod.lift (yoneda.map x ≫ π) (yoneda.map y ≫ π) := by
    ext1
    · rw [Category.assoc, prod.lift_fst, yoneda_map_comp_eq_of_app_eq_map _ q _ hx]
    · rw [Category.assoc, prod.lift_snd, yoneda_map_comp_eq_of_app_eq_map _ q _ hy]
  obtain ⟨d, p, sq, _, h⟩ := exists_isPullback_diag_quotientSheaf B S hS U j b x y
  have hj : (MorphismProperty.monomorphisms Scheme.{u} ⊓ @LocallyOfFiniteType) j.left :=
    have := mono_of_isEtaleEquivalenceRelation j
    ⟨inferInstanceAs (Mono j.left), locallyOfFiniteType_isEtaleEquivalenceRelation j⟩
  rw [← hq] at sq
  exact presheaf_pullback_snd_of_isPullback sq (MorphismProperty.of_isPullback h hj)

end Space

end AlgebraicGeometry
