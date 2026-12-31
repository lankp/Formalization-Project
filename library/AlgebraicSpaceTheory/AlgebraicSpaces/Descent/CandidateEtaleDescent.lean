/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/CandidateEtaleDescent.lean,
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatChartDescent.lean and
StacksFrontier/AlgebraicGeometry/Descent/OpenImmersionFlatChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.OpenImmersionEtaleDescent
public import Preliminaries.SitesAndSheaves.LocallySurjectiveFactorization

/-!
# The descended sheaf is a quotient of the descent datum

Let `f : X ⟶ Y` be a morphism of presheaves on the big fppf site of `S`, `h : h_a ⟶ Y`, and
`q : c ⟶ a` surjective, flat and locally of finite presentation.  The base change `A` of `f` along
`h_c ⟶ h_a ⟶ Y` maps to `X ×[Y] h_a` by a locally surjective morphism.  So a morphism `A ⟶ h_b` that
is invariant under the descent datum defines a morphism `X ×[Y] h_a ⟶ h_b`.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_datumToPullback_of_flat`,
  `AlgebraicGeometry.Space.isLocallySurjective_datumToPullback`
* `AlgebraicGeometry.Space.exists_comparison_of_invariant`

## References

* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- If `q : c ⟶ a` is surjective, flat and locally of finite presentation, then `d ×[a] c ⟶ d`
generates a covering sieve for every `s : d ⟶ a`. -/
theorem generate_singleton_pullback_fst_mem_bigFppf_topology
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    {d : BigFppfOver B S hS} (s : d ⟶ a) :
    Sieve.generate (Presieve.singleton (pullback.fst s q)) ∈ BigFppfOver.topology B S hS d := by
  have sq := (IsPullback.of_hasPullback s q).map (BigFppfOver.toScheme B S hS)
  exact sieve_generate_singleton_mem_topology_over_of_flat B S hS (pullback.fst s q)
    (MorphismProperty.of_isPullback sq.flip hqs) (MorphismProperty.of_isPullback sq.flip hqf)
    (MorphismProperty.of_isPullback sq.flip hqp)

/-- A section `ξ` of `X ×[Y] h_a` over `s : T ⟶ a` lifts to the descent datum `A` over `T ×[a] c`.
-/
theorem exists_lift_comp_eq (sq : IsPullback m r f (yoneda.map q ≫ h))
    {κ : A ⟶ pullback f h} (hκ1 : κ ≫ pullback.fst f h = m)
    (hκ2 : κ ≫ pullback.snd f h = r ≫ yoneda.map q) {T : BigFppfOver B S hS} {s : T ⟶ a}
    (ξ : yoneda.obj T ⟶ pullback f h) (hξ : ξ ≫ pullback.snd f h = yoneda.map s) :
    ∃ β : yoneda.obj (pullback s q) ⟶ A,
      β ≫ κ = yoneda.map (pullback.fst s q) ≫ ξ ∧ β ≫ r = yoneda.map (pullback.snd s q) := by
  obtain ⟨β, h1, h2⟩ := exists_lift_of_descentDatum sq ξ hξ
    (pullback.fst s q) (pullback.snd s q) pullback.condition
  refine ⟨β, pullback.hom_ext ?_ ?_, h2⟩
  · rw [Category.assoc, hκ1, h1, Category.assoc]
  · rw [Category.assoc, hκ2, ← Category.assoc, h2, Category.assoc, hξ,
      ← Functor.map_comp, ← Functor.map_comp, pullback.condition]

/-- Let `A` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a morphism `q : c ⟶ a` that
is surjective, flat and locally of finite presentation.  Then `A ⟶ X ×[Y] h_a` is locally
surjective. -/
theorem isLocallySurjective_datumToPullback_of_flat (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      ((IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
        (by rw [sq.w, Category.assoc])) := by
  refine Presheaf.isLocallySurjective_of_forall_yoneda _ _ fun T ξ ↦ ?_
  obtain ⟨s, hs⟩ := yoneda.map_surjective (ξ ≫ pullback.snd f h)
  obtain ⟨β, hβ, -⟩ := exists_lift_comp_eq sq
    ((IsPullback.of_hasPullback f h).lift_fst _ _ (by rw [sq.w, Category.assoc]))
    ((IsPullback.of_hasPullback f h).lift_snd _ _ _) ξ hs.symm
  exact ⟨_, _, β, generate_singleton_pullback_fst_mem_bigFppf_topology hqs hqf hqp s, hβ⟩

/-- Let `A` be the base change of `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`, for a surjective étale morphism
`q : c ⟶ a`.  Then `A ⟶ X ×[Y] h_a` is locally surjective. -/
theorem isLocallySurjective_datumToPullback (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q)) :
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      ((IsPullback.of_hasPullback f h).lift m (r ≫ yoneda.map q)
        (by rw [sq.w, Category.assoc])) :=
  isLocallySurjective_datumToPullback_of_flat sq hqs inferInstance inferInstance

/-- Let `κ : A ⟶ X ×[Y] h_a` be the canonical morphism from the descent datum, assumed locally
surjective, `e : A ≅ h_v` over `h_c`, and `k : v ⟶ b` a morphism over `a`.  If any two morphisms to
`v` that agree over `X` and over `a` agree after `k`, then `k` factors through a morphism
`X ×[Y] h_a ⟶ h_b` over `h_a`. -/
theorem exists_comparison_of_invariant
    {bb v : BigFppfOver B S hS} {i : bb ⟶ a} {k : v ⟶ bb} {w : v ⟶ c}
    {κ : A ⟶ pullback f h} (hκ1 : κ ≫ pullback.fst f h = m)
    (hκ2 : κ ≫ pullback.snd f h = r ≫ yoneda.map q)
    (hls : Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS) κ)
    (hki : k ≫ i = w ≫ q)
    (e : A ≅ yoneda.obj v) (he : e.hom ≫ yoneda.map w = r)
    (hinv : ∀ ⦃W : BigFppfOver B S hS⦄ (ζ₁ ζ₂ : W ⟶ v),
      yoneda.map ζ₁ ≫ e.inv ≫ m = yoneda.map ζ₂ ≫ e.inv ≫ m →
      ζ₁ ≫ w ≫ q = ζ₂ ≫ w ≫ q → ζ₁ ≫ k = ζ₂ ≫ k) :
    ∃ l : pullback f h ⟶ yoneda.obj bb,
      κ ≫ l = e.hom ≫ yoneda.map k ∧ l ≫ yoneda.map i = pullback.snd f h := by
  have key (W : (BigFppfOver B S hS)ᵒᵖ) (z : A.obj W) :
      yoneda.map (e.hom.app W z) = yonedaEquiv.symm z ≫ e.hom := by
    rw [yonedaEquiv_symm_naturality_right]
    exact ((Equiv.symm_apply_eq _).2 (yonedaEquiv_yoneda_map _).symm).symm
  obtain ⟨l, hl⟩ := Presheaf.exists_comp_eq_of_isLocallySurjective κ
    ((isSheaf_iff_isSheaf_of_type _ _).1 (BigFppfOver.isSheaf_yoneda_obj B S hS bb))
    (e.hom ≫ yoneda.map k) fun W z₁ z₂ hz ↦ by
      have hκ : yonedaEquiv.symm z₁ ≫ κ = yonedaEquiv.symm z₂ ≫ κ := by
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, hz]
      refine hinv (e.hom.app W z₁) (e.hom.app W z₂) ?_ (yoneda.map_injective ?_)
      · rw [key, key, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← hκ1, reassoc_of% hκ]
      · simp only [Functor.map_comp, key, Category.assoc, reassoc_of% he, ← hκ2, reassoc_of% hκ]
  refine ⟨l, hl, Presheaf.hom_ext_of_isLocallySurjective κ
    ((isSheaf_iff_isSheaf_of_type _ _).1 (BigFppfOver.isSheaf_yoneda_obj B S hS a)) ?_⟩
  rw [← Category.assoc, hl, hκ2, Category.assoc, ← Functor.map_comp, hki, ← he, Functor.map_comp,
    Category.assoc]

end AlgebraicGeometry.Space
