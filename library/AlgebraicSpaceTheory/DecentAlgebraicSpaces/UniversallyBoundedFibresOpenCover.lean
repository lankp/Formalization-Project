/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/UniversallyBoundedFibresOpenCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibresComposition

/-!
# Universally bounded fibres and open covers of the source

Let `X = ⋃ U_i` be a finite open cover of the source of a morphism. If `m_i` bounds the degrees of
the fibres of `U_i ⟶ Y`, then `∑ m_i` bounds the degrees of the fibres of `X ⟶ Y`.

## Main results

* `AlgebraicGeometry.boundsFiberDegrees_of_openCover`: the statement for a morphism of schemes
* `AlgebraicGeometry.Space.hasUniversallyBoundedFibers_of_finite_openCover`: the statement for a
  morphism from a scheme to an algebraic space

## References

* [Stacks Project, Tag 03J4](https://stacks.math.columbia.edu/tag/03J4)
* [Stacks Project, Tag 03JA](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Tag 03JL](https://stacks.math.columbia.edu/tag/03JL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-- A finite locally free scheme over the spectrum of a field is finite and discrete. -/
private theorem finite_and_discreteTopology_of_isFiniteLocallyFreeOfRank {K : Type u} [Field K]
    {Z : Scheme.{u}} (p : Z ⟶ Spec (.of K)) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank p r) : Finite Z ∧ DiscreteTopology Z := by
  have : IsAffineHom p := h.toIsAffineHom
  have : IsAffine Z := isAffine_of_isAffineHom p
  let _ : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  obtain ⟨-, hfin, -⟩ := (isFiniteLocallyFreeOfRank_iff_finrank_sections_eq p r).mp h
  have : IsArtinianRing ↑Γ(Z, ⊤) := IsArtinianRing.of_finite K ↑Γ(Z, ⊤)
  have : Finite (Spec Γ(Z, ⊤)) := inferInstanceAs (Finite (PrimeSpectrum ↑Γ(Z, ⊤)))
  exact ⟨Finite.of_equiv _ Z.isoSpec.hom.homeomorph.toEquiv.symm,
    Z.isoSpec.hom.homeomorph.discreteTopology_iff.mpr
      (inferInstanceAs (DiscreteTopology (PrimeSpectrum ↑Γ(Z, ⊤))))⟩

/-- A scheme with a finite open cover by finite discrete schemes is finite and discrete. -/
private theorem finite_and_discreteTopology_of_openCover {Z : Scheme.{u}} (𝒱 : Z.OpenCover)
    [Finite 𝒱.I₀] (hfin : ∀ i, Finite (𝒱.X i)) (hdisc : ∀ i, DiscreteTopology (𝒱.X i)) :
    Finite Z ∧ DiscreteTopology Z := by
  refine ⟨?_, ⟨eq_bot_of_singletons_open fun z ↦ ?_⟩⟩
  · have huniv : (Set.univ : Set Z).Finite := by
      rw [← 𝒱.iUnion_range]
      exact Set.finite_iUnion fun i ↦ have := hfin i; Set.finite_range _
    exact Set.finite_univ_iff.mp huniv
  · obtain ⟨i, w, hw⟩ := 𝒱.exists_eq z
    have hw' : IsOpen ({w} : Set (𝒱.X i)) := have := hdisc i; isOpen_discrete _
    have himg := (𝒱.f i).isOpenEmbedding.isOpenMap _ hw'
    rwa [Set.image_singleton, hw] at himg

/-- Let `Z` be a scheme over the spectrum of a field `K` with a finite open cover `Z_i`. If `Z_i` is
finite locally free of a rank at most `m_i` over `K`, then `Z` is finite locally free of a rank at
most `∑ m_i`. -/
private theorem exists_rank_le_sum_of_openCover {K : Type u} [Field K] {Z : Scheme.{u}}
    (p : Z ⟶ Spec (.of K))
    (𝒱 : Z.OpenCover) [Fintype 𝒱.I₀] (m : 𝒱.I₀ → ℕ)
    (h : ∀ i, ∃ r ≤ m i, IsFiniteLocallyFreeOfRank (𝒱.f i ≫ p) r) :
    ∃ r ≤ ∑ i, m i, IsFiniteLocallyFreeOfRank p r := by
  choose r hr hrank using h
  have hfd i := finite_and_discreteTopology_of_isFiniteLocallyFreeOfRank (𝒱.f i ≫ p) _ (hrank i)
  obtain ⟨_, _⟩ :=
    finite_and_discreteTopology_of_openCover 𝒱 (fun i ↦ (hfd i).1) fun i ↦ (hfd i).2
  let _ : Algebra K ↑Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop).hom.toAlgebra
  let _ (i : 𝒱.I₀) : Algebra K ↑Γ(𝒱.X i, ⊤) :=
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (𝒱.f i ≫ p).appTop).hom.toAlgebra
  have hsec i := (isFiniteLocallyFreeOfRank_iff_finrank_sections_eq (𝒱.f i ≫ p) (r i)).1 (hrank i)
  have (i : 𝒱.I₀) : Module.Finite K ↑Γ(𝒱.X i, ⊤) := (hsec i).2.1
  have h (i : 𝒱.I₀) : ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop) ≫ (𝒱.f i).appTop =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (𝒱.f i ≫ p).appTop := by
    rw [Scheme.Hom.comp_appTop, Category.assoc]
  let L : ↑Γ(Z, ⊤) →ₐ[K] ∀ i, ↑Γ(𝒱.X i, ⊤) := AlgHom.pi fun i ↦
    { (𝒱.f i).appTop.hom with
      commutes' := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (h i)) }
  have hL : Function.Injective L := fun s s' h ↦ 𝒱.ext_elem s s' fun i ↦ congrFun h i
  refine ⟨Module.finrank K ↑Γ(Z, ⊤), ?_, (isFiniteLocallyFreeOfRank_iff_finrank_sections_eq p _).2
    ⟨inferInstance, Module.Finite.of_injective L.toLinearMap hL, rfl⟩⟩
  calc Module.finrank K ↑Γ(Z, ⊤)
      ≤ Module.finrank K (∀ i, ↑Γ(𝒱.X i, ⊤)) :=
        LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hL
    _ = ∑ i, Module.finrank K ↑Γ(𝒱.X i, ⊤) := Module.finrank_pi_fintype K
    _ ≤ ∑ i, m i := Finset.sum_le_sum fun i _ ↦ (hsec i).2.2.le.trans (hr i)

/-- Let `𝒰` be a finite open cover of the source of a morphism of schemes `f : X ⟶ Y`. If `m i`
bounds the degrees of the fibres of `𝒰.X i ⟶ Y`, then `∑ i, m i` bounds the degrees of the fibres of
`f`. -/
theorem boundsFiberDegrees_of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : X.OpenCover)
    [hUfin : Fintype 𝒰.I₀] (m : 𝒰.I₀ → ℕ)
    (hbnd : ∀ i, BoundsFiberDegrees (𝒰.f i ≫ f) (m i : ℤ)) :
    BoundsFiberDegrees f ((∑ i, m i : ℕ) : ℤ) := by
  intro y
  let 𝒱 : (f.fiber y).OpenCover := Scheme.Pullback.openCoverOfLeft 𝒰 f (Y.fromSpecResidueField y)
  let _ : Fintype 𝒱.I₀ := hUfin
  obtain ⟨r, hr, hrank⟩ := exists_rank_le_sum_of_openCover (K := Y.residueField y)
      (f.fiberToSpecResidueField y) 𝒱 m fun i ↦ by
    obtain ⟨r, hr, hrank⟩ := hbnd i y
    have h : 𝒱.f i ≫ f.fiberToSpecResidueField y = (𝒰.f i ≫ f).fiberToSpecResidueField y :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    exact ⟨r, by exact_mod_cast hr, h ▸ hrank⟩
  exact ⟨r, by exact_mod_cast hr, hrank⟩

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If the fibres of `χ : h_V ⟶ X` are universally bounded, there is an integer that bounds the
degrees of the fibres of every base change of `χ` to the spectrum of a field. -/
private theorem exists_forall_boundsFiberDegrees {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {V : BigFppfOver B S hS}
    {χ : yoneda.obj V ⟶ X} (h : HasUniversallyBoundedFibers B S hS V χ) :
    ∃ n : ℕ, ∀ {k : Type u} [Field k] {A P : BigFppfOver B S hS}
      (_ : (BigFppfOver.toScheme B S hS).obj A ≅ Spec (.of k)) {ξ : yoneda.obj A ⟶ X} {q : P ⟶ V}
      {p : P ⟶ A},
      IsPullback (yoneda.map q) (yoneda.map p) χ ξ →
        BoundsFiberDegrees ((BigFppfOver.toScheme B S hS).map p) n := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n.toNat, fun {k} _ {A P} hA {ξ q p} hP y ↦ ?_⟩
  obtain ⟨W, p', i, r, hr, hrank, hW⟩ := hn k A hA ξ
  let e : P ≅ W := yoneda.preimageIso (hP.isoIsPullback _ _ hW)
  have he : p = e.hom ≫ p' := yoneda.map_injective (by simp [e])
  have : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map p) r := by
    rw [he, Functor.map_comp]
    exact MorphismProperty.RespectsIso.precomp (IsFiniteLocallyFreeOfRank.property r) _ _ hrank
  obtain ⟨r', hr', h⟩ := boundsFiberDegrees_of_isFiniteLocallyFreeOfRank
    ((BigFppfOver.toScheme B S hS).map p) r y
  exact ⟨r', hr'.trans (hr.trans (Int.self_le_toNat n)), h⟩

/-- Let `Ψ : h_W ⟶ X` be a representable morphism and `V_l` a finite open cover of the scheme `W`.
If the fibres of `h_{V_l} ⟶ X` are universally bounded for every `l`, then so are the fibres of `Ψ`.
-/
theorem hasUniversallyBoundedFibers_of_finite_openCover
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W : BigFppfOver B S hS}
    (Ψ : yoneda.obj W ⟶ X) (hΨ : yoneda.relativelyRepresentable Ψ)
    {L : Type u} [Finite L] (V : L → BigFppfOver B S hS) (σ : ∀ l, V l ⟶ W)
    (hopen : ∀ l, _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (σ l)))
    (hsurj : ∀ w : (BigFppfOver.toScheme B S hS).obj W,
      ∃ (l : L) (z : (BigFppfOver.toScheme B S hS).obj (V l)),
        (BigFppfOver.toScheme B S hS).map (σ l) z = w)
    (hbnd : ∀ l, HasUniversallyBoundedFibers B S hS (V l) (yoneda.map (σ l) ≫ Ψ)) :
    HasUniversallyBoundedFibers B S hS W Ψ := by
  have hL := Fintype.ofFinite L
  choose n hn using fun l ↦ exists_forall_boundsFiberDegrees B S hS (hbnd l)
  refine ⟨((∑ l, n l : ℕ) : ℤ), fun k _ A hA ξ ↦ ?_⟩
  let F := BigFppfOver.toScheme B S hS
  have hsq l := IsPullback.of_hasPullback (σ l) (hΨ.fst' ξ)
  let 𝒬 : (F.obj (hΨ.pullback ξ)).OpenCover :=
    Scheme.Cover.mkOfCovers L (fun l ↦ F.obj (pullback (σ l) (hΨ.fst' ξ)))
      (fun l ↦ F.map (pullback.snd (σ l) (hΨ.fst' ξ)))
      (fun x ↦ by
        obtain ⟨l, z, hz⟩ := hsurj (F.map (hΨ.fst' ξ) x)
        obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback ((hsq l).map F) z x hz
        exact ⟨l, w, hw⟩)
      fun l ↦ MorphismProperty.of_isPullback (P := @_root_.AlgebraicGeometry.IsOpenImmersion)
        ((hsq l).map F) (hopen l)
  have hfib := boundsFiberDegrees_of_openCover (hUfin := hL) (F.map (hΨ.snd ξ)) 𝒬 n fun l ↦ by
    have h := ((hsq l).map yoneda).paste_vert (hΨ.isPullback' ξ)
    rw [← Functor.map_comp] at h
    exact F.map_comp _ _ ▸ hn l hA h
  obtain ⟨r, hr, hrank⟩ := exists_rank_le_of_boundsFiberDegrees_of_iso _ hA hfib
  exact ⟨hΨ.pullback ξ, hΨ.snd ξ, _, r, hr, hrank, hΨ.isPullback' ξ⟩

end Space

end AlgebraicGeometry

end
