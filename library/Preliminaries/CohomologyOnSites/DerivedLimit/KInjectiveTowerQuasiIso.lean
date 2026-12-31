/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/KInjectiveTowerQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceUnderBounds

/-!
# The limit of K-injective resolutions of the truncations of a complex

Let `O` be a sheaf of rings on a site and `K` a complex of `O`-modules.

## Main results

* `DCAG.Cohomology.quasiIso_to_limit_of_truncGE_resolutions`: `K` is quasi-isomorphic to the limit
  of an inverse system of K-injective resolutions of its truncations `τ_{≥ -n} K`, if the
  cohomology of its cohomology sheaves vanishes above a uniform bound on enough objects.

## References

* [Stacks Project, Tag 070Q](https://stacks.math.columbia.edu/tag/070Q)
* [Stacks Project, Tag 070M](https://stacks.math.columbia.edu/tag/070M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

section Comparison

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- Let `f : E ⟶ X` be a map in `D(A)` that is an isomorphism on `H^i` for `i ≥ n`, where `X` has no
cohomology in degrees `< n`.  Then `f` is the map `E ⟶ τ_{≥ n} E` up to an isomorphism. -/
private lemma exists_iso_truncGE_of_isIso_homologyMap {E X : DerivedCategory A} (f : E ⟶ X) (n : ℤ)
    [X.IsGE n] (hf : ∀ i, n ≤ i → IsIso ((DerivedCategory.homologyFunctor A i).map f)) :
    ∃ e : (DerivedCategory.TStructure.t.truncGE n).obj E ≅ X,
      (DerivedCategory.TStructure.t.truncGEπ n).app E ≫ e.hom = f := by
  have hfac := DerivedCategory.TStructure.t.π_descTruncGE f n
  have : IsIso (DerivedCategory.TStructure.t.descTruncGE f n) := by
    refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ ?_
    rcases lt_or_ge i n with hi | hi
    · exact isIso_of_source_target_iso_zero _
        (DerivedCategory.isZero_of_isGE _ n i hi).isoZero
        (DerivedCategory.isZero_of_isGE _ n i hi).isoZero
    · have := DerivedCategory.isIso_homologyMap_truncGEπ_app n i hi E
      have h := hf i hi
      rw [← hfac, Functor.map_comp] at h
      exact IsIso.of_isIso_comp_left ((DerivedCategory.homologyFunctor A i).map
        ((DerivedCategory.TStructure.t.truncGEπ n).app E)) _
  exact ⟨asIso _, hfac⟩

/-- A complex that is quasi-isomorphic to `τ_{≥ n} K` has no cohomology in degrees `< n`. -/
private lemma isGE_Q_obj_of_quasiIso {K I : CochainComplex A ℤ} {n : ℤ} (f : K.truncGE n ⟶ I)
    (hf : QuasiIso f) : (DerivedCategory.Q.obj I).IsGE n :=
  DerivedCategory.TStructure.t.isGE_of_iso (asIso (DerivedCategory.Q.map f)) n

/-- The map `K ⟶ I` that a quasi-isomorphism `τ_{≥ n} K ⟶ I` induces is an isomorphism on `H^i` for
`i ≥ n`. -/
private lemma isIso_homologyMap_πTruncGE_comp {K I : CochainComplex A ℤ} {n i : ℤ}
    (f : K.truncGE n ⟶ I) (hf : QuasiIso f) (hi : n ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor A i).map
      (DerivedCategory.Q.map (K.πTruncGE n ≫ f))) := by
  have : IsIso ((DerivedCategory.homologyFunctor A i).map (DerivedCategory.Q.map (K.πTruncGE n))) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A i) _).2
      ((quasiIsoAt_iff_isIso_homologyMap _ i).1 (K.quasiIsoAt_πTruncGE n i hi))
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Let `X` be an inverse system in `D(A)` with compatible maps `fₙ : E ⟶ Xₙ` that are isomorphisms
on `H^i` for `i ≥ -n`, where `Xₙ` has no cohomology in degrees `< -n`.  Then `X` is isomorphic to
the inverse system of the truncations `τ_{≥ -n} E`, compatibly with the maps from `E`. -/
private lemma exists_truncGETower_iso {E : DerivedCategory A} {X : ℕᵒᵖ ⥤ DerivedCategory A}
    (f : ∀ n : ℕ, E ⟶ X.obj ⟨n⟩) (hX : ∀ n : ℕ, (X.obj ⟨n⟩).IsGE (-(n : ℤ)))
    (hf : ∀ (n : ℕ) (i : ℤ), -(n : ℤ) ≤ i →
      IsIso ((DerivedCategory.homologyFunctor A i).map (f n)))
    (hfac : ∀ n, f (n + 1) ≫ X.map (homOfLE (Nat.le_succ n)).op = f n) :
    ∃ e : ∀ n : ℕ, X.obj ⟨n⟩ ≅ (DCAG.DerivedLimit.truncGETower A E).obj ⟨n⟩,
      (∀ n : ℕ, f n ≫ (e n).hom = (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) ∧
      ∀ n : ℕ, X.map (homOfLE (Nat.le_succ n)).op ≫ (e n).hom = (e (n + 1)).hom ≫
        (DCAG.DerivedLimit.truncGETower A E).map (homOfLE (Nat.le_succ n)).op := by
  choose e he using fun n ↦ exists_iso_truncGE_of_isIso_homologyMap (f n) (-(n : ℤ)) (hf n)
  have he' (n : ℕ) : f n ≫ (e n).inv =
      (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
    rw [← he n, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨fun n ↦ (e n).symm, he', fun n ↦ (cancel_epi (e (n + 1)).hom).1 ?_⟩
  rw [DCAG.DerivedLimit.truncGETower_map_homOfLE_succ]
  have : ((DCAG.DerivedLimit.truncGETower A E).obj ⟨n⟩).IsGE (-((n + 1 : ℕ) : ℤ)) :=
    DerivedCategory.TStructure.t.isGE_of_ge
      ((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj E) _ (-(n : ℤ)) (by lia)
  refine DerivedCategory.TStructure.t.from_truncGE_obj_ext ?_
  have h := DerivedCategory.TStructure.t.π_natTransTruncGEOfLE_app
    (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) (by lia) E
  have h' : (DerivedCategory.TStructure.t.truncGEπ (-((n + 1 : ℕ) : ℤ))).app E ≫
      (e (n + 1)).hom ≫ X.map (homOfLE (Nat.le_succ n)).op ≫ (e n).inv =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E := by
    rw [reassoc_of% he (n + 1), reassoc_of% hfac n, he' n]
  exact h'.trans (h.symm.trans
    (congrArg (_ ≫ ·) ((e (n + 1)).hom_inv_id_assoc (Z := _) _).symm))

/-- A derived limit of an inverse system is a derived limit of every isomorphic one. -/
private lemma exists_distTriang_of_iso {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {X Y : ℕᵒᵖ ⥤ D}
    [HasProduct fun n : ℕ ↦ X.obj ⟨n⟩] [HasProduct fun n : ℕ ↦ Y.obj ⟨n⟩]
    (e : ∀ n : ℕ, X.obj ⟨n⟩ ≅ Y.obj ⟨n⟩)
    (he : ∀ n : ℕ, X.map (homOfLE (Nat.le_succ n)).op ≫ (e n).hom =
      (e (n + 1)).hom ≫ Y.map (homOfLE (Nat.le_succ n)).op)
    {L : D} {p : L ⟶ ∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩} {δ : (∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧}
    (h : Triangle.mk p (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) (n + 1) ≫ X.map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang D) :
    ∃ (p' : L ⟶ ∏ᶜ fun n : ℕ ↦ Y.obj ⟨n⟩) (δ' : _ ⟶ _),
      (∀ n, p' ≫ Pi.π _ n = p ≫ Pi.π _ n ≫ (e n).hom) ∧
      Triangle.mk p' (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) (n + 1) ≫ Y.map (homOfLE (Nat.le_succ n)).op) δ' ∈
          distTriang D := by
  let i : (∏ᶜ fun n : ℕ ↦ X.obj ⟨n⟩) ≅ ∏ᶜ fun n : ℕ ↦ Y.obj ⟨n⟩ :=
    ⟨Limits.Pi.map fun n ↦ (e n).hom, Limits.Pi.map fun n ↦ (e n).inv, by ext; simp, by ext; simp⟩
  have hi (n : ℕ) : i.hom ≫ Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) n = Pi.π _ n ≫ (e n).hom := by
    simp [i]
  have hi' (n : ℕ) : i.inv ≫ Pi.π _ n ≫ (e n).hom = Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) n := by
    rw [← hi, Iso.inv_hom_id_assoc]
  have h₁ : (p ≫ i.hom) ≫ i.inv = 𝟙 L ≫ p := by simp
  have h₂ : (Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) n -
      Pi.π (fun n : ℕ ↦ Y.obj ⟨n⟩) (n + 1) ≫ Y.map (homOfLE (Nat.le_succ n)).op) ≫ i.inv =
        i.inv ≫ Pi.lift fun n : ℕ ↦ Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) n -
          Pi.π (fun n : ℕ ↦ X.obj ⟨n⟩) (n + 1) ≫ X.map (homOfLE (Nat.le_succ n)).op := by
    refine (cancel_mono i.hom).1 (Pi.hom_ext _ _ fun n ↦ ?_)
    simp [hi, Preadditive.comp_sub, Preadditive.sub_comp, he, hi', reassoc_of% hi']
  obtain ⟨δ', h'⟩ :=
    exists_distinguished_of_iso (p ≫ i.hom) _ _ h (Iso.refl _) i.symm i.symm h₁ h₂
  exact ⟨_, δ', fun n ↦ by rw [Category.assoc, hi], h'⟩

end Comparison

/-- Let `K` be a complex of `O`-modules and `𝓘` an inverse system of K-injective complexes, with
transition maps that are split epimorphisms in each degree, that resolves the truncations
`τ_{≥ -n} K` compatibly.  Suppose that every object of the site has a covering by members of a class
`B`, and that `H^p(V, H^q(K)) = 0` for `V ∈ B`, `p > d` and `q < 0`.  Then the canonical map
`K ⟶ lim 𝓘` is a quasi-isomorphism. -/
@[stacks 070Q]
theorem quasiIso_to_limit_of_truncGE_resolutions {C : Type u} [Category.{u} C]
    {J : GrothendieckTopology C} (O : Sheaf J RingCat.{u})
    [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} O)]
    (K : CochainComplex (SheafOfModules.{u} O) ℤ)
    (𝓘 : ℕᵒᵖ ⥤ CochainComplex (SheafOfModules.{u} O) ℤ)
    (f : ∀ n : ℕ, K.truncGE (-(n : ℤ)) ⟶ 𝓘.obj ⟨n⟩)
    (hf : ∀ n : ℕ, QuasiIso (f n))
    (hcompat : ∀ n : ℕ,
      K.πTruncGE (-((n + 1 : ℕ) : ℤ)) ≫ f (n + 1) ≫ 𝓘.map (homOfLE (Nat.le_succ n)).op =
        K.πTruncGE (-(n : ℤ)) ≫ f n)
    (h𝓘 : ∀ n : ℕ, (𝓘.obj ⟨n⟩).IsKInjective)
    (hsplit : ∀ (n : ℕ) (i : ℤ), IsSplitEpi ((𝓘.map (homOfLE (Nat.le_succ n)).op).f i))
    [HasLimit 𝓘] (γ : K ⟶ limit 𝓘)
    (hγ : ∀ n : ℕ, γ ≫ limit.π 𝓘 ⟨n⟩ = K.πTruncGE (-(n : ℤ)) ≫ f n)
    (B : Set C) (d : ℕ)
    (hB : ∀ U : C, ∃ 𝒰 : PreZeroHypercover.{u} U, 𝒰.sieve₀ ∈ J U ∧ ∀ i, B (𝒰.X i))
    (hvan : ∀ V : C, B V → ∀ p : ℕ, d < p → ∀ q : ℤ, q < 0 →
      IsZero (moduleCohomology O V p
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u} O) q).obj
          (DerivedCategory.Q.obj K)))) :
    QuasiIso γ := by
  obtain ⟨_, hprod, _, _, hmain⟩ :=
    CochainComplex.isKInjective_limit_and_isDerivedLimit_of_isSplitEpi 𝓘 h𝓘 hsplit
  obtain ⟨γ₀, hγ₀, hiff⟩ := hmain K f hf hcompat
  rw [show γ = γ₀ from limit.hom_ext fun ⟨n⟩ ↦ by rw [hγ n, hγ₀ n]]
  refine hiff.mpr fun L c p δ hT hc ↦ ?_
  obtain ⟨e, he, he'⟩ := exists_truncGETower_iso (X := 𝓘 ⋙ DerivedCategory.Q)
    (fun n ↦ DerivedCategory.Q.map (K.πTruncGE (-(n : ℤ)) ≫ f n))
    (fun n ↦ isGE_Q_obj_of_quasiIso (f n) (hf n))
    (fun n i hi ↦ isIso_homologyMap_πTruncGE_comp (f n) (hf n) hi)
    (fun n ↦ by
      rw [Functor.comp_map, ← Functor.map_comp, Category.assoc, hcompat n])
  have : HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower _ (DerivedCategory.Q.obj K)).obj
      ⟨n⟩ :=
    hasLimit_of_iso (F := Discrete.functor fun n : ℕ ↦ (𝓘 ⋙ DerivedCategory.Q).obj ⟨n⟩)
      (Discrete.natIso fun n ↦ e n.as)
  obtain ⟨p', δ', hp', hT'⟩ := exists_distTriang_of_iso e he' hT
  refine isIso_to_isDerivedLimit_truncGETower_of_cohomology_vanishing O _ (d : ℤ) (by lia) B hB
    (fun V hV p hp q hq ↦ hvan V hV p (by exact_mod_cast hp) q hq) L _ ⟨δ', hT'⟩ c fun n ↦ ?_
  rw [← he n, ← hc n, hp', Category.assoc, Category.assoc]

end DCAG.Cohomology
