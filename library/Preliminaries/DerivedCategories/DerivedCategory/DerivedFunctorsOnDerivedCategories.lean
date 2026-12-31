/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorsOnDerivedCategories.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Refinements
import Mathlib.CategoryTheory.Abelian.CommSq
import Preliminaries.DerivedCategories.DerivedCategory.Opposite

/-!
# Resolutions of complexes by a class of objects

Let `P` be a class of objects of an abelian category `A`, containing a zero object.  If every object
of `A` is a subobject of an object of `P`, then every bounded below complex is quasi-isomorphic to a
bounded below complex with terms in `P`; dually for quotients and bounded above complexes.  Bounded
means strictly or in cohomology, and the bound is kept.

## Main results

* `CochainComplex.exists_quasiIso_prop_isStrictlyGE`: Stacks 05T6, parts (1) and (2).
* `CochainComplex.exists_quasiIso_prop`: Stacks 05T7, parts (1) and (2).

## References

* [Stacks Project, Tag 05T6](https://stacks.math.columbia.edu/tag/05T6)
* [Stacks Project, Tag 05T7](https://stacks.math.columbia.edu/tag/05T7)
-/

universe v u

open CategoryTheory Limits HomologicalComplex Opposite

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace CochainComplex

/-! ### The inductive construction -/

section Transport

variable {ι : Type*} {c : ComplexShape ι}

/-- The complex obtained from `L` by replacing each object `L.X n` by an isomorphic one. -/
private def transport (L : HomologicalComplex A c) (Y : ι → A)
    (ε : ∀ n, Y n ≅ L.X n) : HomologicalComplex A c where
  X := Y
  d i j := (ε i).hom ≫ L.d i j ≫ (ε j).inv
  shape i j h := by simp [L.shape i j h]
  d_comp_d' i j k _ _ := by simp

/-- The complex `transport L Y ε` is isomorphic to `L`. -/
private def transportIso (L : HomologicalComplex A c) (Y : ι → A)
    (ε : ∀ n, Y n ≅ L.X n) : transport L Y ε ≅ L :=
  Hom.isoOfComponents ε (fun i j _ ↦ by simp [transport])

/-- A complex all of whose objects are isomorphic to objects satisfying `P` is isomorphic to a
complex all of whose objects satisfy `P`. -/
private lemma exists_iso_prop (P : ObjectProperty A) (L : HomologicalComplex A c)
    (h : ∀ n, ∃ Y, P Y ∧ Nonempty (Y ≅ L.X n)) :
    ∃ (L' : HomologicalComplex A c) (_ : L' ≅ L), ∀ n, P (L'.X n) := by
  choose Y hY hiso using h
  exact ⟨transport L Y (fun n ↦ (hiso n).some), transportIso L Y _, hY⟩

/-- Extending along an embedding a complex all of whose terms satisfy `P` gives a complex
isomorphic to one all of whose terms satisfy `P`. -/
private lemma exists_iso_prop_extend {ι' : Type*} {c' : ComplexShape ι'} (P : ObjectProperty A)
    [P.ContainsZero] (e : c.Embedding c') (N : HomologicalComplex A c) (hN : ∀ n, P (N.X n)) :
    ∃ (L : HomologicalComplex A c') (_ : L ≅ N.extend e), ∀ n, P (L.X n) := by
  obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
  refine exists_iso_prop P _ (fun n ↦ ?_)
  by_cases! hn : ∃ k, e.f k = n
  · obtain ⟨k, hk⟩ := hn
    exact ⟨N.X k, hN k, ⟨(extendXIso N e hk).symm⟩⟩
  · exact ⟨Z, hPZ, ⟨hZ.iso (isZero_extend_X _ _ _ hn)⟩⟩

/-- A morphism of complexes inducing a monomorphism and an epimorphism on homology in every
degree is a quasi-isomorphism. -/
private lemma quasiIso_of_mono_of_epi_homologyMap {K L : HomologicalComplex A c} (φ : K ⟶ L)
    (hm : ∀ j, Mono (homologyMap φ j)) (he : ∀ j, Epi (homologyMap φ j)) : QuasiIso φ where
  quasiIsoAt j := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have := hm j
    have := he j
    exact isIso_of_mono_of_epi _

end Transport

namespace propResolution

suppress_compilation

/-- A choice, for every object `X` of `A`, of a monomorphism from `X` into an object
satisfying `P`. -/
private structure Cover (P : ObjectProperty A) where
  /-- the chosen object containing `X` -/
  obj : A → A
  prop : ∀ X, P (obj X)
  /-- the chosen monomorphism `X ⟶ obj X` -/
  incl : ∀ X, X ⟶ obj X
  mono_incl : ∀ X, Mono (incl X)

/-- A morphism annihilated by the projection to a cokernel factors, up to refinements, through
the morphism that cokernel is taken of. -/
private lemma exists_factor_of_comp_cokernel_π_eq_zero {X Y W : A} (h : X ⟶ Y) (u : W ⟶ Y)
    (hu : u ≫ cokernel.π h = 0) :
    ∃ (W' : A) (π : W' ⟶ W) (_ : Epi π) (x : W' ⟶ X), π ≫ u = x ≫ h :=
  (Limits.CokernelCofork.IsColimit.comp_π_eq_zero_iff_up_to_refinements
    (cokernelIsCokernel h) u).1 hu

/-- In a pushout square of an abelian category, a pair of morphisms to the two other corners whose
images in the pushout cancel comes, up to refinements, from a morphism to the initial corner. -/
private lemma exists_lift_of_isPushout {X₁ X₂ X₃ X₄ : A} {f : X₁ ⟶ X₂} {g : X₁ ⟶ X₃}
    {inl : X₂ ⟶ X₄} {inr : X₃ ⟶ X₄} (sq : IsPushout f g inl inr) {W : A}
    (s : W ⟶ X₂) (t : W ⟶ X₃) (hst : s ≫ inl + t ≫ inr = 0) :
    ∃ (W' : A) (π : W' ⟶ W) (_ : Epi π) (w : W' ⟶ X₁),
      π ≫ s = w ≫ f ∧ π ≫ t = -(w ≫ g) := by
  obtain ⟨W', π, hπ, w, hw⟩ := sq.exact_shortComplex.exact_up_to_refinements (biprod.lift s t)
    (show biprod.lift s t ≫ biprod.desc inl inr = 0 by rwa [biprod.lift_desc])
  obtain ⟨w, hw'⟩ : ∃ w : W' ⟶ X₁, π ≫ biprod.lift s t = w ≫ biprod.lift f (-g) := ⟨w, hw⟩
  refine ⟨W', π, hπ, w, ?_, ?_⟩
  · have h := hw' =≫ biprod.fst
    rwa [Category.assoc, Category.assoc, biprod.lift_fst, biprod.lift_fst] at h
  · have h := hw' =≫ biprod.snd
    rwa [Category.assoc, Category.assoc, biprod.lift_snd, biprod.lift_snd,
      Preadditive.comp_neg] at h

/-- One rung of the inductive construction of a resolution of a cochain complex `M`: the terms
of the resolution in degrees `k - 1` and `k`, the differential between them and the map from
`M` in degree `k`, together with the induced monomorphism from the opcycles of `M` into the
cokernel of that differential. -/
private structure Rung (M : CochainComplex A ℕ) (P : ObjectProperty A) (k : ℕ) where
  /-- the term in degree `k - 1` of the resolution constructed so far -/
  Ym : A
  /-- the term in degree `k` of the resolution constructed so far -/
  Y : A
  hY : P Y
  /-- the differential into degree `k` -/
  δ : Ym ⟶ Y
  /-- the component in degree `k` of the map from `M` -/
  α : M.X k ⟶ Y
  hα : Mono α
  /-- the induced monomorphism from the opcycles of `M` into those of the resolution -/
  β : M.opcycles k ⟶ cokernel δ
  hβ : Mono β
  hβα : M.pOpcycles k ≫ β = α ≫ cokernel.π δ

variable {P : ObjectProperty A}

/-- Criterion for the morphism induced on the opcycles in degree `k + 1` by `γ` to be a
monomorphism: a morphism to `M.X (k + 1)` annihilated by `γ` is, up to refinements, a
boundary. -/
private lemma mono_descOpcycles {M : CochainComplex A ℕ} {k : ℕ} {Z : A}
    (γ : M.X (k + 1) ⟶ Z) (h : M.d k (k + 1) ≫ γ = 0)
    (H : ∀ ⦃W : A⦄ (x : W ⟶ M.X (k + 1)), x ≫ γ = 0 →
      ∃ (W' : A) (π : W' ⟶ W) (_ : Epi π) (t : W' ⟶ M.X k), π ≫ x = t ≫ M.d k (k + 1)) :
    Mono (M.descOpcycles γ k (prev_nat_succ k) h) := by
  rw [Preadditive.mono_iff_cancel_zero]
  intro W z hz
  obtain ⟨W₁, π₁, _, x, hx⟩ := surjective_up_to_refinements_of_epi (M.pOpcycles (k + 1)) z
  have hxγ : x ≫ γ = 0 := by
    simpa only [Category.assoc, hz, comp_zero, M.p_descOpcycles] using
      (hx =≫ M.descOpcycles γ k (prev_nat_succ k) h).symm
  obtain ⟨W₂, π₂, _, t, ht⟩ := H x hxγ
  rw [← cancel_epi (π₂ ≫ π₁), comp_zero, Category.assoc, hx, ← Category.assoc, ht,
    Category.assoc, M.d_pOpcycles, comp_zero]

namespace Rung

variable {M : CochainComplex A ℕ} {k : ℕ}

/-- The pushout of the opcycles of the resolution constructed so far and of `M.X (k + 1)`
over the opcycles of `M`. -/
private abbrev pushoutObj (r : Rung M P k) : A :=
  pushout r.β (M.fromOpcycles k (k + 1))

/-- The differential into degree `k + 1` of the resolution. -/
private abbrev stepδ (c : Cover P) (r : Rung M P k) :
    r.Y ⟶ c.obj r.pushoutObj :=
  cokernel.π r.δ ≫ pushout.inl r.β (M.fromOpcycles k (k + 1)) ≫ c.incl r.pushoutObj

/-- The component in degree `k + 1` of the map from `M` to the resolution. -/
private abbrev stepα (c : Cover P) (r : Rung M P k) :
    M.X (k + 1) ⟶ c.obj r.pushoutObj :=
  pushout.inr r.β (M.fromOpcycles k (k + 1)) ≫ c.incl r.pushoutObj

/-- The commutation rule of the inductive step. -/
private lemma d_comp_stepα (c : Cover P) (r : Rung M P k) :
    M.d k (k + 1) ≫ r.stepα c = r.α ≫ r.stepδ c := by
  rw [← M.p_fromOpcycles k (k + 1), stepα, stepδ]
  simp only [Category.assoc, ← reassoc_of% pushout.condition, ← reassoc_of% r.hβα]

/-- The differential into degree `k` is annihilated by the next differential. -/
private lemma δ_comp_stepδ (c : Cover P) (r : Rung M P k) : r.δ ≫ r.stepδ c = 0 := by
  simp [stepδ]

/-- The lifting property of the inductive step: a morphism to `M.X (k + 1)` whose image in the
cokernel of the differential into degree `k + 1` vanishes is, up to refinements, a boundary
of `M`. -/
private lemma step_lift (c : Cover P) (r : Rung M P k) {W : A} (x : W ⟶ M.X (k + 1))
    (hx : x ≫ r.stepα c ≫ cokernel.π (r.stepδ c) = 0) :
    ∃ (W' : A) (π : W' ⟶ W) (_ : Epi π) (t : W' ⟶ M.X k), π ≫ x = t ≫ M.d k (k + 1) := by
  have hm := c.mono_incl r.pushoutObj
  obtain ⟨W₁, π₁, _, v, hv⟩ := exists_factor_of_comp_cokernel_π_eq_zero (r.stepδ c)
    (x ≫ r.stepα c) (by rwa [Category.assoc])
  have key : (-(v ≫ cokernel.π r.δ)) ≫ pushout.inl r.β (M.fromOpcycles k (k + 1))
      + (π₁ ≫ x) ≫ pushout.inr r.β (M.fromOpcycles k (k + 1)) = 0 := by
    have h : ((π₁ ≫ x) ≫ pushout.inr r.β (M.fromOpcycles k (k + 1))) ≫ c.incl r.pushoutObj
        = ((v ≫ cokernel.π r.δ) ≫ pushout.inl r.β (M.fromOpcycles k (k + 1)))
          ≫ c.incl r.pushoutObj := by
      simpa only [Category.assoc] using hv
    rw [Preadditive.neg_comp, (cancel_mono (c.incl r.pushoutObj)).1 h, neg_add_cancel]
  obtain ⟨W₂, π₂, _, w, -, hw₂⟩ := exists_lift_of_isPushout
    (IsPushout.of_hasPushout r.β (M.fromOpcycles k (k + 1))) _ _ key
  obtain ⟨W₃, π₃, _, t, ht⟩ := surjective_up_to_refinements_of_epi (M.pOpcycles k) (-w)
  refine ⟨W₃, π₃ ≫ π₂ ≫ π₁, inferInstance, t, ?_⟩
  calc (π₃ ≫ π₂ ≫ π₁) ≫ x = π₃ ≫ π₂ ≫ π₁ ≫ x := by simp
    _ = π₃ ≫ (-(w ≫ M.fromOpcycles k (k + 1))) := by rw [← hw₂]
    _ = (π₃ ≫ (-w)) ≫ M.fromOpcycles k (k + 1) := by simp
    _ = t ≫ M.d k (k + 1) := by rw [ht, Category.assoc, M.p_fromOpcycles]

/-- The inductive step: the next term of the resolution is an object satisfying `P` which
contains the pushout `pushoutObj`. -/
private def step (c : Cover P) (r : Rung M P k) : Rung M P (k + 1) where
  Ym := r.Y
  Y := c.obj r.pushoutObj
  hY := c.prop _
  δ := r.stepδ c
  α := r.stepα c
  hα := by
    have := r.hβ
    have := c.mono_incl r.pushoutObj
    exact mono_comp _ _
  β := M.descOpcycles (r.stepα c ≫ cokernel.π (r.stepδ c)) k (prev_nat_succ k)
    (by rw [← Category.assoc, r.d_comp_stepα, Category.assoc, cokernel.condition, comp_zero])
  hβ := mono_descOpcycles _ _ (fun _ x hx ↦ r.step_lift c x hx)
  hβα := M.p_descOpcycles _ _ _ _

/-- The rung in degree `0`: an object satisfying `P` containing `M.X 0`, with zero
differential. -/
private def base (c : Cover P) (M : CochainComplex A ℕ) : Rung M P 0 where
  Ym := c.obj (M.X 0)
  Y := c.obj (M.X 0)
  hY := c.prop _
  δ := 0
  α := c.incl (M.X 0)
  hα := c.mono_incl _
  β := M.descOpcycles (c.incl (M.X 0) ≫ cokernel.π (0 : c.obj (M.X 0) ⟶ c.obj (M.X 0))) 0
    prev_nat_zero (by rw [M.shape 0 0 (by simp), zero_comp])
  hβ := by
    have := c.mono_incl (M.X 0)
    refine (mono_comp_iff_of_isIso (M.pOpcycles 0) _).1 ?_
    rw [M.p_descOpcycles]
    exact mono_comp _ _
  hβα := M.p_descOpcycles _ _ _ _

end Rung

/-- The rungs of the resolution of `M` determined by the choice `c`. -/
private def rung (c : Cover P) (M : CochainComplex A ℕ) : ∀ k, Rung M P k :=
  Nat.rec (Rung.base c M) (fun _ r ↦ r.step c)

private lemma rung_zero_δ (c : Cover P) (M : CochainComplex A ℕ) : (rung c M 0).δ = 0 := rfl

/-- The resolution of the cochain complex `M` determined by the choice `c`. -/
private abbrev resolution (c : Cover P) (M : CochainComplex A ℕ) :
    CochainComplex A ℕ :=
  CochainComplex.of (fun k ↦ (rung c M k).Y) (fun k ↦ (rung c M (k + 1)).δ)
    (fun k ↦ (rung c M (k + 1)).δ_comp_stepδ c)

private lemma resolution_d (c : Cover P) (M : CochainComplex A ℕ) (k : ℕ) :
    (resolution c M).d k (k + 1) = (rung c M (k + 1)).δ :=
  CochainComplex.of_d (fun k ↦ (rung c M k).Y) (fun k ↦ (rung c M (k + 1)).δ) k

/-- The degreewise monomorphic map from `M` into its resolution. -/
private def resolutionMap (c : Cover P) (M : CochainComplex A ℕ) :
    M ⟶ resolution c M where
  f k := (rung c M k).α
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [resolution_d]
    exact ((rung c M i).d_comp_stepα c).symm

/-- The defining property of the monomorphism recorded by the rung in degree `k`, read on the
resolution. -/
private lemma pOpcycles_comp_rung_β (c : Cover P) (M : CochainComplex A ℕ) (k : ℕ) :
    M.pOpcycles k ≫ (rung c M k).β
      = (resolutionMap c M).f k ≫ cokernel.π (rung c M k).δ :=
  (rung c M k).hβα

/-- The differential into degree `j` of the resolution is annihilated by the projection to the
cokernel of the differential recorded by the rung in degree `j`. -/
private lemma resolution_d_comp_cokernel_π (c : Cover P) (M : CochainComplex A ℕ) (j : ℕ) :
    (resolution c M).d ((ComplexShape.up ℕ).prev j) j ≫ cokernel.π (rung c M j).δ = 0 := by
  cases j with
  | zero => rw [prev_nat_zero, (resolution c M).shape 0 0 (by simp), zero_comp]
  | succ k =>
    rw [prev_nat_succ, resolution_d]
    exact cokernel.condition _

/-- A morphism to the source of the differential recorded by the rung in degree `j` may be
replaced by a morphism to the term of degree `j - 1` of the resolution. -/
private lemma exists_factor_resolution_d (c : Cover P) (M : CochainComplex A ℕ) (j : ℕ)
    {W : A} (t : W ⟶ (rung c M j).Ym) :
    ∃ u : W ⟶ (resolution c M).X ((ComplexShape.up ℕ).prev j),
      u ≫ (resolution c M).d ((ComplexShape.up ℕ).prev j) j = t ≫ (rung c M j).δ := by
  cases j with
  | zero =>
    rw [prev_nat_zero]
    exact ⟨0, by rw [zero_comp, rung_zero_δ, comp_zero]⟩
  | succ k =>
    rw [prev_nat_succ]
    exact ⟨t, by rw [resolution_d]; rfl⟩

/-- Injectivity on cohomology: a cocycle of `M` whose image in the resolution is a boundary is,
up to refinements, a boundary. -/
private lemma mono_homologyMap_resolutionMap (c : Cover P) (M : CochainComplex A ℕ) (j : ℕ) :
    Mono (homologyMap (resolutionMap c M) j) := by
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _
    ((ComplexShape.up ℕ).prev j) j (j + 1) rfl (CochainComplex.next ℕ j)]
  intro W x₂ hx₂ y₁ hy₁
  have := (rung c M j).hβ
  rw [← M.comp_pOpcycles_eq_zero_iff_up_to_refinements x₂ ((ComplexShape.up ℕ).prev j) rfl,
    ← cancel_mono (rung c M j).β, zero_comp, Category.assoc, pOpcycles_comp_rung_β,
    ← Category.assoc, hy₁, Category.assoc, resolution_d_comp_cokernel_π, comp_zero]

/-- Surjectivity on cohomology: a cocycle of the resolution is, up to refinements, the image of
a cocycle of `M` modulo a boundary. -/
private lemma epi_homologyMap_resolutionMap (c : Cover P) (M : CochainComplex A ℕ) (j : ℕ) :
    Epi (homologyMap (resolutionMap c M) j) := by
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _
    ((ComplexShape.up ℕ).prev j) j (j + 1) rfl (CochainComplex.next ℕ j)]
  intro W y₂ hy₂
  have hm := c.mono_incl (rung c M j).pushoutObj
  rw [resolution_d] at hy₂
  have h₀ : (y₂ ≫ cokernel.π (rung c M j).δ)
      ≫ pushout.inl (rung c M j).β (M.fromOpcycles j (j + 1)) = 0 :=
    zero_of_comp_mono (c.incl (rung c M j).pushoutObj) (by
      rwa [Category.assoc, Category.assoc])
  obtain ⟨W₁, π₁, _, w, hw₁, hw₂⟩ := exists_lift_of_isPushout
    (IsPushout.of_hasPushout (rung c M j).β (M.fromOpcycles j (j + 1)))
    (y₂ ≫ cokernel.π (rung c M j).δ) 0 (by rw [h₀, zero_comp, add_zero])
  have hwg : w ≫ M.fromOpcycles j (j + 1) = 0 := by simpa using hw₂.symm
  obtain ⟨W₂, π₂, _, x₂, hx₂⟩ := surjective_up_to_refinements_of_epi (M.pOpcycles j) w
  have hcyc : x₂ ≫ M.d j (j + 1) = 0 := by
    rw [← M.p_fromOpcycles j (j + 1), ← Category.assoc, ← hx₂, Category.assoc, hwg, comp_zero]
  have hstep : (π₂ ≫ π₁ ≫ y₂ - x₂ ≫ (resolutionMap c M).f j)
      ≫ cokernel.π (rung c M j).δ = 0 := by
    have h : x₂ ≫ (resolutionMap c M).f j ≫ cokernel.π (rung c M j).δ
        = π₂ ≫ π₁ ≫ y₂ ≫ cokernel.π (rung c M j).δ := by
      rw [← pOpcycles_comp_rung_β, ← Category.assoc, ← hx₂, Category.assoc, ← hw₁]
    simp only [Preadditive.sub_comp, Category.assoc, ← h, sub_self]
  obtain ⟨W₃, π₃, _, u, hu⟩ := exists_factor_of_comp_cokernel_π_eq_zero _ _ hstep
  obtain ⟨y₁, hy₁⟩ := exists_factor_resolution_d c M j u
  refine ⟨W₃, π₃ ≫ π₂ ≫ π₁, inferInstance, π₃ ≫ x₂,
    by rw [Category.assoc, hcyc, comp_zero], y₁, ?_⟩
  rw [Preadditive.comp_sub, ← hy₁, sub_eq_iff_eq_add] at hu
  simp only [Category.assoc] at hu ⊢
  rw [hu, add_comm]

private lemma quasiIso_resolutionMap (c : Cover P) (M : CochainComplex A ℕ) :
    QuasiIso (resolutionMap c M) :=
  quasiIso_of_mono_of_epi_homologyMap _ (mono_homologyMap_resolutionMap c M)
    (epi_homologyMap_resolutionMap c M)

/-- **Stacks 05T6(1)** for cochain complexes indexed by `ℕ`: if every object of `A` is a
subobject of an object satisfying `P`, then every cochain complex `M` indexed by `ℕ` admits a
degreewise monomorphic quasi-isomorphism into a cochain complex all of whose terms satisfy `P`. -/
private lemma exists_mono_quasiIso_of_prop_nat (P : ObjectProperty A)
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (M : CochainComplex A ℕ) :
    ∃ (N : CochainComplex A ℕ) (f : M ⟶ N) (_ : ∀ k, Mono (f.f k)) (_ : QuasiIso f),
      ∀ k, P (N.X k) := by
  choose Y hY i hi using hP
  exact ⟨resolution ⟨Y, hY, i, hi⟩ M, resolutionMap _ M, fun k ↦ (rung _ M k).hα,
    quasiIso_resolutionMap _ M, fun k ↦ (rung _ M k).hY⟩

/-- **Stacks 05T6(1)**: a cochain complex `K` with `K.X n = 0` for `n < a` admits a degreewise
monomorphic quasi-isomorphism into a complex `L` with `L.X n = 0` for `n < a` and all `L.X n`
satisfying `P`. -/
private lemma exists_mono_quasiIso_of_prop_of_isStrictlyGE (P : ObjectProperty A)
    [P.ContainsZero] (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (a : ℤ)
    (K : CochainComplex A ℤ) [K.IsStrictlyGE a] :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : ∀ n, Mono (f.f n)) (_ : QuasiIso f)
      (_ : ∀ n, P (L.X n)), L.IsStrictlyGE a := by
  let e := ComplexShape.embeddingUpIntGE a
  have hef : ∀ k : ℕ, e.f k = a + k := fun _ ↦ rfl
  obtain ⟨N, f, hmono, hqis, hPN⟩ := exists_mono_quasiIso_of_prop_nat P hP (K.truncGE' e)
  obtain ⟨L, i, hPL⟩ := exists_iso_prop_extend P e N hPN
  have hex : ∀ n, Mono ((extendMap f e).f n) := fun n ↦ by
    by_cases hn : n < a
    · exact (isZero_extend_X _ _ _ (fun k ↦ by rw [hef]; lia)).mono _
    · have hn' : e.f (n - a).toNat = n := by rw [hef]; lia
      rw [extendMap_f f e hn']
      have := hmono (n - a).toNat
      infer_instance
  have : QuasiIso (extendMap f e) := (quasiIso_extendMap_iff f e).mpr hqis
  have : IsIso (K.πTruncGE a) := (K.isIso_πTruncGE_iff a).2 inferInstance
  obtain ⟨φ, _⟩ : ∃ φ : K ⟶ (K.truncGE' e).extend e, IsIso φ := ⟨K.πTruncGE a, ‹_›⟩
  refine ⟨L, φ ≫ extendMap f e ≫ i.inv, fun n ↦ ?_, inferInstance, hPL,
    isStrictlyGE_of_iso i.symm a⟩
  have := hex n
  rw [comp_f, comp_f]
  infer_instance

end propResolution

/-- **Stacks 05T6.** Let `A` be an abelian category, let `P` be a class of objects of `A`
containing a zero object and such that every object of `A` is a subobject of an object
satisfying `P`, and let `a : ℤ`. Let `K` be a cochain complex with `H ^ n (K) = 0` for `n < a`.
Then there is a quasi-isomorphism `f : K ⟶ L` with all `L.X n` satisfying `P` and `L.X n = 0`
for `n < a`; and if moreover `K.X n = 0` for `n < a`, then `f` can be chosen with all `f.f n`
monomorphisms. Part (1) of the source is the case of a strictly bounded below `K`, part (2) the
statement without the last clause. -/
@[stacks 05T6]
public theorem exists_quasiIso_prop_isStrictlyGE (P : ObjectProperty A) [P.ContainsZero]
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (i : X ⟶ Y), Mono i) (a : ℤ)
    (K : CochainComplex A ℤ) [K.IsGE a] :
    ∃ (L : CochainComplex A ℤ) (f : K ⟶ L) (_ : QuasiIso f) (_ : ∀ n, P (L.X n))
      (_ : K.IsStrictlyGE a → ∀ n, Mono (f.f n)), L.IsStrictlyGE a := by
  obtain ⟨L, f, hmono, hqis, hPL, hGE⟩ :=
    propResolution.exists_mono_quasiIso_of_prop_of_isStrictlyGE P hP a (K.truncGE a)
  have : QuasiIso (K.πTruncGE a) := (K.quasiIso_πTruncGE_iff a).mpr inferInstance
  refine ⟨L, K.πTruncGE a ≫ f, inferInstance, hPL, fun hK n ↦ ?_, hGE⟩
  have : IsIso (K.πTruncGE a) := (K.isIso_πTruncGE_iff a).2 hK
  have := hmono n
  rw [comp_f]
  infer_instance

/-- Let every object of `A` be a quotient of an object of `P`, and let `Hⁿ(K) = 0` for `n > a`.
Then there is a quasi-isomorphism `L ⟶ K` with terms `Lⁿ` in `P`, zero for `n > a`, which is an
epimorphism in every degree if `Kⁿ = 0` for `n > a`. -/
private lemma exists_quasiIso_prop_isStrictlyLE (P : ObjectProperty A) [P.ContainsZero]
    (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p) (a : ℤ)
    (K : CochainComplex A ℤ) [K.IsLE a] :
    ∃ (L : CochainComplex A ℤ) (f : L ⟶ K) (_ : QuasiIso f) (_ : ∀ n, P (L.X n))
      (_ : K.IsStrictlyLE a → ∀ n, Epi (f.f n)), L.IsStrictlyLE a := by
  let E := opEquivalence A
  have : P.op.ContainsZero :=
    have ⟨Z, hZ, h⟩ := P.exists_prop_of_containsZero
    ⟨op Z, hZ.op, h⟩
  have hK : (E.functor.obj (op K)).IsGE (-a) :=
    (isGE_iff _ _).2 fun i hi ↦ exactAt_op (K.exactAt_of_isLE a (-i) (by lia)) i
  obtain ⟨L, f, _, hPL, hf, _⟩ := exists_quasiIso_prop_isStrictlyGE P.op
    (fun X ↦ have ⟨Y, hY, p, _⟩ := hP X.unop; ⟨op Y, hY, p.op, inferInstance⟩) (-a)
    (E.functor.obj (op K))
  let g : op K ⟶ E.inverse.obj L := E.toAdjunction.homEquiv _ _ f
  have hg : E.functor.map g = f ≫ E.counitIso.inv.app L := by
    rw [← cancel_mono (E.counitIso.hom.app L), Category.assoc, Iso.inv_hom_id_app]
    exact ((E.toAdjunction.homEquiv_counit _ _ g).symm.trans
      ((E.toAdjunction.homEquiv _ _).symm_apply_apply f)).trans (Category.comp_id f).symm
  refine ⟨(E.inverse.obj L).unop, g.unop,
    (quasiIso_opEquivalence_functor_map_iff g.unop).1 ?_, fun n ↦ hPL (-n), fun h n ↦ ?_,
    (isStrictlyLE_iff _ _).2 fun i hi ↦ (L.isZero_of_isStrictlyGE (-a) (-i) (by lia)).unop⟩
  · rw [Quiver.Hom.op_unop, hg]
    infer_instance
  · have := hf ((isStrictlyGE_iff _ _).2 fun i hi ↦
      (K.isZero_of_isStrictlyLE a (-i) (by lia)).op) (-n)
    have h' : Mono ((E.functor.map g).f (-n)) := by
      rw [hg, comp_f]
      infer_instance
    have : Epi (g.unop.f (- -n)) := (op_mono_iff _).1 h'
    rwa [neg_neg] at this

/-- **Stacks 05T7.** Let `A` be an abelian category, let `P` be a class of
objects of `A` containing a zero object and such that every object of `A` is a
quotient of an object satisfying `P`, and let `a : ℤ`.
(1) If `K.X n = 0` for `n > a`, there is a quasi-isomorphism `f : L ⟶ K` with
all `f.f n` epimorphisms, all `L.X n` satisfying `P`, and `L.X n = 0` for
`n > a`.
(2) If `H ^ n (K) = 0` for `n > a`, there is a quasi-isomorphism `f : L ⟶ K`
with all `L.X n` satisfying `P` and `L.X n = 0` for `n > a`. -/
@[stacks 05T7]
public theorem exists_quasiIso_prop (P : ObjectProperty A)
    [P.ContainsZero] (hP : ∀ X : A, ∃ (Y : A) (_ : P Y) (p : Y ⟶ X), Epi p) (a : ℤ) :
    (∀ (K : CochainComplex A ℤ) [K.IsStrictlyLE a],
        ∃ (L : CochainComplex A ℤ) (f : L ⟶ K) (_ : ∀ n, Epi (f.f n)) (_ : QuasiIso f)
          (_ : ∀ n, P (L.X n)), L.IsStrictlyLE a) ∧
      (∀ (K : CochainComplex A ℤ) [K.IsLE a],
        ∃ (L : CochainComplex A ℤ) (f : L ⟶ K) (_ : QuasiIso f) (_ : ∀ n, P (L.X n)),
          L.IsStrictlyLE a) := by
  refine ⟨fun K _ ↦ ?_, fun K _ ↦ ?_⟩
  · obtain ⟨L, f, hf, hPL, hepi, hL⟩ := exists_quasiIso_prop_isStrictlyLE P hP a K
    exact ⟨L, f, hepi inferInstance, hf, hPL, hL⟩
  · obtain ⟨L, f, hf, hPL, -, hL⟩ := exists_quasiIso_prop_isStrictlyLE P hP a K
    exact ⟨L, f, hf, hPL, hL⟩

end CochainComplex
