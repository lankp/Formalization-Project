/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SubobjectFlatDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseCoveringSieveStepOne
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.CandidateEtaleDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineSourceEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafCondition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafConditionDisjointUnion
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Preliminaries.Categories.PullbackCancelMono
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical

/-!
# Descent of a subobject along a flat quasi-compact morphism

Let `r : A ⟶ h_c` be the base change of a morphism of sheaves `f : X ⟶ Y` along
`h_c ⟶ h_a ⟶ Y`, for a surjective flat quasi-compact morphism `q : c ⟶ a` of the big fppf site of
`S`, and let `X ×[Y] h_a` be an algebraic space.  If `r` is a monomorphism and the base change of
`b ⟶ a`, then `X ×[Y] h_a ≅ h_b`.

## Main results

* `AlgebraicGeometry.Space.mono_pullback_snd_of_isAlgebraicSpace`: `X ×[Y] h_a ⟶ h_a` is a
  monomorphism.
* `AlgebraicGeometry.Space.exists_surjective_etale_comparison_atlas`: a surjective étale chart.
* `AlgebraicGeometry.Space.presheaf_pullback_snd_of_isPullback_of_le_monomorphisms_of_flat`

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A surjective flat quasi-compact morphism of the site is an fpqc covering. -/
theorem singleton_mem_fpqcPrecoverage_comap {T' T : BigFppfOver B S hS} (p : T' ⟶ T)
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    (hpc : QuasiCompact ((BigFppfOver.toScheme B S hS).map p)) :
    Presieve.singleton p ∈
      (Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).coverings T := by
  rw [Precoverage.mem_comap_iff, Presieve.map_singleton]
  have := hps
  have := hpf
  have := hpc
  exact Scheme.Hom.singleton_mem_fpqcPrecoverage _

/-- Two sections of an algebraic space over `T` are equal if their restrictions along a surjective
flat quasi-compact morphism `T' ⟶ T` are. -/
theorem eq_of_map_eq_of_flatCover {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) {T' T : BigFppfOver B S hS} (p : T' ⟶ T)
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    (hpc : QuasiCompact ((BigFppfOver.toScheme B S hS).map p))
    (x y : F.obj (op T)) (hxy : F.map p.op x = F.map p.op y) : x = y :=
  Presieve.isSeparatedFor_singleton.1 (IsAlgebraicSpace.isSeparatedFor_fpqc hF
    (singleton_mem_fpqcPrecoverage_comap p hps hpf hpc)) hxy

/-- A property that is stable under base change passes from `q : c ⟶ a` to `T ×[a] c ⟶ T`. -/
private theorem toScheme_map_pullback_fst {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {T a c : BigFppfOver B S hS} (s : T ⟶ a) (q : c ⟶ a)
    (hq : P ((BigFppfOver.toScheme B S hS).map q)) :
    P ((BigFppfOver.toScheme B S hS).map (pullback.fst s q)) :=
  MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback s q).map (BigFppfOver.toScheme B S hS)).flip hq

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- Let `r : A ⟶ h_c` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a surjective flat
quasi-compact morphism `q : c ⟶ a`, and let `X ×[Y] h_a` be an algebraic space.  If `r` is a
monomorphism, then so is `X ×[Y] h_a ⟶ h_a`. -/
theorem mono_pullback_snd_of_isAlgebraicSpace (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hrmono : Mono r) (hPb : IsAlgebraicSpace B S hS (Limits.pullback f h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map q)) :
    Mono (pullback.snd f h) := by
  refine Presheaf.mono_of_forall_yoneda _ fun T x y hxy ↦ ?_
  obtain ⟨s, hs⟩ := yoneda.map_surjective (x ≫ pullback.snd f h)
  have hκ1 := (IsPullback.of_hasPullback f h).lift_fst m (r ≫ yoneda.map q)
    (by rw [sq.w, Category.assoc])
  have hκ2 := (IsPullback.of_hasPullback f h).lift_snd m (r ≫ yoneda.map q)
    (by rw [sq.w, Category.assoc])
  obtain ⟨α, hα, hα'⟩ := exists_lift_comp_eq sq hκ1 hκ2 x hs.symm
  obtain ⟨β, hβ, hβ'⟩ := exists_lift_comp_eq sq hκ1 hκ2 y (hxy.symm.trans hs.symm)
  refine yonedaEquiv.injective (eq_of_map_eq_of_flatCover hPb (pullback.fst s q)
    (toScheme_map_pullback_fst s q hqs) (toScheme_map_pullback_fst s q hqf)
    (toScheme_map_pullback_fst s q hqc) _ _ ?_)
  rw [yonedaEquiv_naturality, yonedaEquiv_naturality, ← hα, ← hβ,
    (cancel_mono r).1 (hα'.trans hβ'.symm)]

/-- Let `i : b ⟶ a` be a monomorphism of the site and `p : T' ⟶ T` surjective, flat and
quasi-compact.  A morphism `T ⟶ a` factors through `i` if its composite with `p` does. -/
theorem exists_comp_eq_of_mono_of_flatCover {b a T T' : BigFppfOver B S hS} {i : b ⟶ a}
    (hmono : Mono i) (p : T' ⟶ T)
    (hps : Surjective ((BigFppfOver.toScheme B S hS).map p))
    (hpf : Flat ((BigFppfOver.toScheme B S hS).map p))
    (hpc : QuasiCompact ((BigFppfOver.toScheme B S hS).map p))
    (s₀ : T ⟶ a) (δ : T' ⟶ b) (hδ : δ ≫ i = p ≫ s₀) :
    ∃ γ : T ⟶ b, γ ≫ i = s₀ := by
  have hgen : Sieve.generate (Presieve.singleton p) ∈
      (Scheme.fpqcPrecoverage.comap (BigFppfOver.toScheme B S hS)).toGrothendieck T :=
    Precoverage.generate_mem_toGrothendieck
      (singleton_mem_fpqcPrecoverage_comap p hps hpf hpc)
  have hbsheaf := (isSheaf_iff_isSheaf_of_type _ _).1
    (BigFppfOver.isSheaf_fpqc_yoneda_obj B S hS b)
  have hfor : Presieve.IsSheafFor (yoneda.obj b) (Presieve.singleton p) :=
    (Presieve.isSheafFor_iff_generate _).2 (hbsheaf _ hgen)
  have hcompat : ∀ {Z : BigFppfOver B S hS} (p₁ p₂ : Z ⟶ T'), p₁ ≫ p = p₂ ≫ p →
      (yoneda.obj b).map p₁.op δ = (yoneda.obj b).map p₂.op δ := by
    intro Z p₁ p₂ hpp
    change p₁ ≫ δ = p₂ ≫ δ
    refine (cancel_mono i).1 ?_
    rw [Category.assoc, Category.assoc, hδ, ← Category.assoc, ← Category.assoc, hpp]
  obtain ⟨γ, hγ, -⟩ := Presieve.isSheafFor_singleton.1 hfor δ hcompat
  refine ⟨γ, eq_of_map_eq_of_flatCover (isAlgebraicSpace_yoneda B S hS a) p hps hpf hpc
    (γ ≫ i) s₀ ?_⟩
  change p ≫ γ ≫ i = p ≫ s₀
  rw [← Category.assoc, show p ≫ γ = δ from hγ, hδ]

/-- Let `u : h_U ⟶ F` have a property `Q` that descends along surjective flat quasi-compact
morphisms, and let `l : F ⟶ h_b` be a monomorphism.  If a surjective flat quasi-compact morphism
`h_v ⟶ h_b` factors through `l`, then `u ≫ l` has `Q`. -/
private theorem toScheme_map_preimage_comp {Q : MorphismProperty Scheme.{u}}
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)] {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {U b v : BigFppfOver B S hS} {u : yoneda.obj U ⟶ F}
    (hu : (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf u) (l : F ⟶ yoneda.obj b) [Mono l]
    {κ : yoneda.obj v ⟶ F} {k : v ⟶ b} (hκ : κ ≫ l = yoneda.map k)
    (hk : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      ((BigFppfOver.toScheme B S hS).map k)) :
    Q ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (u ≫ l))) := by
  obtain ⟨U', s, t, hpb⟩ := hu.1 κ
  obtain ⟨t, rfl⟩ := yoneda.map_surjective t
  have hpb' := isPullback_comp_mono hpb l
  rw [hκ, ← yoneda.map_preimage (u ≫ l)] at hpb'
  exact MorphismProperty.of_isPullback_of_descendsAlong
    ((IsPullback.of_map_of_faithful yoneda hpb').map (BigFppfOver.toScheme B S hS)).flip hk
    (hu.2 _ _ s hpb)

/-- Let `X ×[Y] h_a` be an algebraic space and `l : X ×[Y] h_a ⟶ h_b` a monomorphism whose composite
with the morphism from the descent datum `A ≅ h_v` is `h_v ⟶ h_b`, the base change of a surjective
flat quasi-compact morphism.  Then a surjective étale chart `h_U ⟶ X ×[Y] h_a` composed with `l` is
`h_U ⟶ h_b` for a surjective étale morphism `U ⟶ b`. -/
theorem exists_surjective_etale_comparison_atlas
    (hPb : IsAlgebraicSpace B S hS (Limits.pullback f h))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map q))
    {b v : BigFppfOver B S hS} {i : b ⟶ a} {k : v ⟶ b} {w : v ⟶ c}
    (csq : IsPullback ((BigFppfOver.toScheme B S hS).map k)
      ((BigFppfOver.toScheme B S hS).map w) ((BigFppfOver.toScheme B S hS).map i)
      ((BigFppfOver.toScheme B S hS).map q))
    (e : A ≅ yoneda.obj v)
    (l : Limits.pullback f h ⟶ yoneda.obj b) (hlmono : Mono l)
    (hlκ : (IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
      (by rw [sq.w, Category.assoc]) ≫ l = e.hom ≫ yoneda.map k) :
    ∃ (U : BigFppfOver B S hS) (u : yoneda.obj U ⟶ Limits.pullback f h) (u₀ : U ⟶ b),
      Surjective ((BigFppfOver.toScheme B S hS).map u₀) ∧
      Etale ((BigFppfOver.toScheme B S hS).map u₀) ∧ u ≫ l = yoneda.map u₀ := by
  obtain ⟨U, u, husurj, huetale⟩ := hPb.exists_atlas
  have hκ : (e.inv ≫ (IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
      (by rw [sq.w, Category.assoc])) ≫ l = yoneda.map k := by
    rw [Category.assoc, hlκ, Iso.inv_hom_id_assoc]
  have hk : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      ((BigFppfOver.toScheme B S hS).map k) :=
    ⟨⟨MorphismProperty.of_isPullback csq.flip hqs, MorphismProperty.of_isPullback csq.flip hqf⟩,
      MorphismProperty.of_isPullback csq.flip hqc⟩
  exact ⟨U, u, yoneda.preimage (u ≫ l), toScheme_map_preimage_comp husurj l hκ hk,
    toScheme_map_preimage_comp huetale l hκ hk, (Functor.map_preimage _ _).symm⟩

/-- Let `A ≅ h_v` be the descent datum, and `v ⟶ c ⟶ a` factor through a monomorphism `i : b ⟶ a`.
Then the image of `X ×[Y] h_a ⟶ h_a` lies in the image of `h_b`. -/
theorem range_pullback_snd_le_range_yoneda_map (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map q))
    {b v : BigFppfOver B S hS} {i : b ⟶ a} {k : v ⟶ b} {w : v ⟶ c}
    (hmonoi : Mono i) (hcomm : k ≫ i = w ≫ q) (e : A ≅ yoneda.obj v)
    (he : e.hom ≫ yoneda.map w = r) :
    Subfunctor.range (pullback.snd f h) ≤ Subfunctor.range (yoneda.map i) := by
  intro T s hs
  obtain ⟨x, rfl⟩ := hs
  obtain ⟨s₀, hs₀⟩ : ∃ s : T.unop ⟶ a, (pullback.snd f h).app T x = s := ⟨_, rfl⟩
  have hxs : yonedaEquiv.symm x ≫ pullback.snd f h = yoneda.map s₀ := by
    rw [yonedaEquiv_symm_comp_pullback_snd, hs₀]
  obtain ⟨α, -, hα2⟩ := exists_lift_of_descentDatum sq (yonedaEquiv.symm x) hxs
    (pullback.fst s₀ q) (pullback.snd s₀ q) pullback.condition
  have hβw : yoneda.preimage (α ≫ e.hom) ≫ w = pullback.snd s₀ q := by
    refine yoneda.map_injective ?_
    rw [Functor.map_comp, Functor.map_preimage, Category.assoc, he, hα2]
  have hδ : (yoneda.preimage (α ≫ e.hom) ≫ k) ≫ i = pullback.fst s₀ q ≫ s₀ := by
    rw [Category.assoc, hcomm, ← Category.assoc, hβw, ← pullback.condition]
  obtain ⟨γ, hγ⟩ := exists_comp_eq_of_mono_of_flatCover hmonoi (pullback.fst s₀ q)
    (toScheme_map_pullback_fst s₀ q hqs) (toScheme_map_pullback_fst s₀ q hqf)
    (toScheme_map_pullback_fst s₀ q hqc) s₀ _ hδ
  exact ⟨γ, hγ.trans hs₀.symm⟩

/-- A morphism `F ⟶ h_b` is locally surjective if its composite with some `h_U ⟶ F` is given by a
surjective étale morphism `U ⟶ b`. -/
theorem isLocallySurjective_of_comp_eq_yoneda_map {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {b U : BigFppfOver B S hS} (l : F ⟶ yoneda.obj b) (u : yoneda.obj U ⟶ F) (u₀ : U ⟶ b)
    (hu₀s : Surjective ((BigFppfOver.toScheme B S hS).map u₀))
    (hu₀e : Etale ((BigFppfOver.toScheme B S hS).map u₀)) (hu₀ : u ≫ l = yoneda.map u₀) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) l := by
  refine Presheaf.isLocallySurjective_of_forall_yoneda _ _ fun T x ↦ ?_
  obtain ⟨w, rfl⟩ := yoneda.map_surjective x
  refine ⟨_, pullback.fst w u₀, yoneda.map (pullback.snd w u₀) ≫ u,
    sieve_generate_singleton_mem_topology_over B S hS _ (toScheme_map_pullback_fst w u₀ hu₀s)
      (toScheme_map_pullback_fst w u₀ hu₀e), ?_⟩
  rw [Category.assoc, hu₀, ← Functor.map_comp, ← Functor.map_comp, pullback.condition]

/-- Let `P` be a property of morphisms of schemes, stable under base change, that implies
monomorphism, and `r : A ⟶ h_c` the base change of a morphism of sheaves `f : X ⟶ Y` along
`h_c ⟶ h_a ⟶ Y`, for a surjective flat quasi-compact morphism `q : c ⟶ a`.  Assume that `X ×[Y] h_a`
is an algebraic space, that `r` has `P`, and that `r` is the base change of a morphism `i : b ⟶ a`
with `P`.  Then `X ×[Y] h_a ⟶ h_a` has `P`. -/
theorem presheaf_pullback_snd_of_isPullback_of_le_monomorphisms_of_flat
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    (hPmono : P ≤ MorphismProperty.monomorphisms Scheme.{u})
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (hPb : IsAlgebraicSpace B S hS (Limits.pullback f h))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf r)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqc : QuasiCompact ((BigFppfOver.toScheme B S hS).map q))
    {b v : BigFppfOver B S hS} {i : b ⟶ a} {k : v ⟶ b} {w : v ⟶ c}
    (hi : P ((BigFppfOver.toScheme B S hS).map i))
    (csq : IsPullback ((BigFppfOver.toScheme B S hS).map k)
      ((BigFppfOver.toScheme B S hS).map w) ((BigFppfOver.toScheme B S hS).map i)
      ((BigFppfOver.toScheme B S hS).map q))
    (e : A ≅ yoneda.obj v) (he : e.hom ≫ yoneda.map w = r) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  have hcomm : k ≫ i = w ≫ q := (BigFppfOver.toScheme B S hS).map_injective
    (by simpa only [Functor.map_comp] using csq.w)
  have hRIpre : (MorphismProperty.presheaf
      (P.inverseImage (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  have hmonoi : Mono i := (BigFppfOver.toScheme B S hS).mono_of_mono_map (hPmono _ hi)
  have _ := mono_pullback_snd_of_isAlgebraicSpace sq (mono_of_presheaf hPmono hr) hPb hqs hqf hqc
  obtain ⟨l, hl⟩ := Subfunctor.exists_comp_eq_of_range_le (pullback.snd f h) (yoneda.map i)
    (range_pullback_snd_le_range_yoneda_map sq hqs hqf hqc hmonoi hcomm e he)
  have _ : Mono l := mono_of_mono_fac hl
  have hlκ : (IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
      (by rw [sq.w, Category.assoc]) ≫ l = e.hom ≫ yoneda.map k := by
    rw [← cancel_mono (yoneda.map i), Category.assoc, hl, (IsPullback.of_hasPullback f h).lift_snd,
      Category.assoc, ← Functor.map_comp, hcomm, ← he, Functor.map_comp, Category.assoc]
  have _ : Presheaf.IsLocallyInjective (BigFppfOver.topology B S hS) l :=
    Presheaf.isLocallyInjective_of_injective _ l
      fun T ↦ (mono_iff_injective (l.app T)).1 inferInstance
  obtain ⟨U, u, u₀, hu₀s, hu₀e, hu₀⟩ := exists_surjective_etale_comparison_atlas hPb sq
    hqs hqf hqc csq e l inferInstance hlκ
  have _ := isLocallySurjective_of_comp_eq_yoneda_map l u u₀ hu₀s hu₀e hu₀
  have _ := Presheaf.isIso_of_isLocallyInjective_of_isLocallySurjective
    (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY) (BigFppfOver.isSheaf_yoneda_obj B S hS b) l
  rw [← hl]
  exact MorphismProperty.RespectsIso.precomp _ l _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS P i).2 hi)

end AlgebraicGeometry.Space
