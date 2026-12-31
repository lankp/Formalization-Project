/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Central
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.DiagonalIdeal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.SphericalFibre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureTransform
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TwistRestriction
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.SphericalTwist.BothAdjoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.SphericalTwist.Twist
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.KernelTriangle
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullback

/-!
# GL26 Theorem 1.7: the twist `Φ_{C_π}` on `D^b_coh` of a spherical fibre

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Theorem 1.7** (`thm:elliptic_fibration_autoequivalence`), the fibre statement: the twist along the
spherical object `𝒪_C` has a left and a right adjoint, so it is fully faithful by the spanning class
of the `𝒪_C[n]` and their right orthogonal, and an equivalence
(`SphericalTwist.EvaluationData.isEquivalence_of_isSphericalFamily_of_isRightAdjoint`, from Stacks
0G24 and 09J1).  For `π : C ⟶ P`.

## Main definitions

* `pullPushDbAdj`: the adjunction `Lπ^* ⊣ Rπ_*` between `D^b_coh(P)` and `D^b_coh(C)`, when both
  functors preserve `D^b_coh` (`π` flat; `π` proper, Stacks 08GK).
* `structureShiftDb X n`: `𝒪_X[n]` as an object of `D^b_coh(X)`, with
  `pullStructureShiftIso : Lπ^*(𝒪_P[n]) ≅ 𝒪_C[n]`.

## Main results

* `isEquivalence_resFunctor_of_twist`: the restriction of a twist to a triangulated subcategory is
  an equivalence, if it is exact and has both adjoints.
* `isSphericalFamily_structureShiftDb`: the objects `𝒪_C[n]` form a spherical family of
  `D^b_coh(C)`, from facts about `Hom` groups of `D(𝒪_C)`, and
  `IsSphericalFibre.isSphericalFamily_structureShiftDb`: they do for a spherical fibre.
* **`isEquivalence_resFunctor_diagCone`**: for `IsSphericalFibre π`, the restriction of
  `Φ_{C_π}` (`C_π` the cone of `𝒪 ⟶ RΔ_*𝒪`, `Elliptic.diagCone`) to `D^b_coh(C)` is an
  equivalence, given a lift `Lπ^*Rπ_* ≅ Φ_𝒪` of the counit, the semisimplicity of `D^b_coh(P)`,
  the implication from `Hom(F, 𝒪_C[n]) = 0` for all `n` to `Hom(𝒪_C[n], F) = 0` for all `n`, and a
  left and a right adjoint of the restriction.

## Implementation notes

### Boundedness

The category is `D^b_coh(C)`: `Rπ_*F ∈ D^b_coh(P)` (hypothesis `hpush`) is what makes the groups
`Hom(𝒪_C[n], F)` finitely generated and almost all zero (`finite_of_adjunction`,
`bounded_of_adjunction`); `Lπ^*` preserves `D^b_coh` (`hpull`) only because `π` is flat, which is
where flatness of the fibration enters.

The triangulated structure of `D^b_coh` is the instance `AlgebraicSpace.isTriangulated_dbCoh`.

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08GK.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Pretriangulated
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples.Elliptic

open DCAG.AlgebraicSpace DCAG.IntegralTransform.Elliptic

open DCAG.Examples.SphericalTwist DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

section Restriction

variable {D₀ : Type*} [Category D₀] [Preadditive D₀] [HasZeroObject D₀] [HasShift D₀ ℤ]
  [∀ n : ℤ, (shiftFunctor D₀ n).Additive] [Pretriangulated D₀]
  (Q : ObjectProperty D₀) [Q.IsTriangulated]
  {G M T : D₀ ⥤ D₀} (hG : ∀ A, Q A → Q (G.obj A)) (hT : ∀ A, Q A → Q (T.obj A))
  (α : G ⟶ M) (β : M ⟶ T) (γ : T ⟶ G ⋙ shiftFunctor D₀ (1 : ℤ))
  (τ : M ⟶ 𝟭 D₀) (hτ : ∀ A, Q A → IsIso (τ.app A))

include hτ in
/-- **The restricted twist is an equivalence**: if the restriction of `G` to `Q` with `resEval`
carries the evaluation data of an adjunction `L ⊣ R` (`adjunctionEvaluationData`) for a spherical
family `X n ≅ L (N n)`, an object without nonzero morphisms to the `X n` has none from them, `T` is
exact, and the restriction of `T` to `Q` has a left and a right adjoint, then this restriction is an
equivalence (`EvaluationData.isEquivalence_of_isSphericalFamily_of_isRightAdjoint`). -/
theorem isEquivalence_resFunctor_of_twist
    (hdist : ∀ A, Q A → Triangle.mk (α.app A) (β.app A) (γ.app A) ∈ distTriang D₀)
    {P₀ : Type*} [Category P₀] [Preadditive P₀] {L : P₀ ⥤ Q.FullSubcategory}
    {R : Q.FullSubcategory ⥤ P₀} (adj : L ⊣ R) [L.Additive] [R.Additive]
    (lam : R ⋙ L ⟶ Mates.resFunctor G hG)
    (hlam : ∀ A, lam.app A ≫ (resEval Q hG α τ).app A = adj.counit.app A)
    [∀ A, IsIso (lam.app A)] {N : ℤ → P₀} {X : ℤ → Q.FullSubcategory}
    (j : ∀ n : ℤ, L.obj (N n) ≅ X n)
    (hvan : ∀ n m : ℤ, n ≠ m → ∀ g : N n ⟶ N m, g = 0)
    (hfull : ∀ (n : ℤ) (t : X n ⟶ X n), ∃ s : N n ⟶ N n, t = indHom j s)
    (hdec : ∀ A, ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (c : ∀ i, N (n i) ⟶ R.obj A),
      Nonempty (IsColimit (Cofan.mk (R.obj A) c)))
    {d : ℤ} {θ : ∀ k : ℤ, X k ⟶ X (k + d)} (hX : IsSphericalFamily X d θ)
    (hto : ∀ F, (∀ (n : ℤ) (b : F ⟶ X n), b = 0) → ∀ (n : ℤ) (a : X n ⟶ F), a = 0)
    [T.CommShift ℤ] [T.IsTriangulated]
    [(Mates.resFunctor T hT).IsLeftAdjoint] [(Mates.resFunctor T hT).IsRightAdjoint] :
    (Mates.resFunctor T hT).IsEquivalence :=
  (adjunctionEvaluationData adj (resEval Q hG α τ) lam hlam j hvan hfull
      hdec).isEquivalence_of_isSphericalFamily_of_isRightAdjoint
    (Mates.resFunctor T hT) (resUnit Q hT β τ hτ) (resConn Q hG hT γ)
    (res_distinguished Q hG hT α β γ τ hτ hdist) hX hto

end Restriction

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {C P : AlgebraicSpaces B S hS} (π : C ⟶ P)
  (hpull : ∀ V, DbCoh P V → DbCoh C ((pull π).obj V))
  (hpush : ∀ F, DbCoh C F → DbCoh P ((push π).obj F))

/-- `Lπ^*` on `D^b_coh`.  An abbreviation, so that the additivity of a lifted functor applies. -/
abbrev pullDb : (DbCoh P).FullSubcategory ⥤ (DbCoh C).FullSubcategory :=
  (DbCoh C).lift ((DbCoh P).ι ⋙ pull π) fun V ↦ hpull V.obj V.property

/-- `Rπ_*` on `D^b_coh`.  An abbreviation, so that the additivity of a lifted functor applies. -/
abbrev pushDb : (DbCoh C).FullSubcategory ⥤ (DbCoh P).FullSubcategory :=
  (DbCoh P).lift ((DbCoh C).ι ⋙ push π) fun F ↦ hpush F.obj F.property

/-- The adjunction `Lπ^* ⊣ Rπ_*` on `D^b_coh`. -/
def pullPushDbAdj : pullDb π hpull ⊣ pushDb π hpush :=
  (pullPushAdj π).restrictFullyFaithful (DbCoh P).fullyFaithfulι (DbCoh C).fullyFaithfulι
    (Iso.refl _) (Iso.refl _)

/-- If `Lπ^*` and `Rπ_*` preserve `D^b_coh`, the counit of the adjunction `Lπ^* ⊣ Rπ_*` between
`D^b_coh(P)` and `D^b_coh(C)` is, on underlying objects, the counit of `Lπ^* ⊣ Rπ_*` between
`D(𝒪_P)` and `D(𝒪_C)`. -/
theorem map_pullPushDbAdj_counit_app (F : (DbCoh C).FullSubcategory) :
    (DbCoh C).ι.map ((pullPushDbAdj π hpull hpush).counit.app F) =
      (pullPushAdj π).counit.app F.obj := by
  have h := Adjunction.map_restrictFullyFaithful_counit_app (pullPushAdj π)
    (DbCoh P).fullyFaithfulι (DbCoh C).fullyFaithfulι (L := pullDb π hpull)
    (R := pushDb π hpush) (Iso.refl _) (Iso.refl _) F
  refine h.trans ?_
  simp

instance pushDb_additive : (pushDb π hpush).Additive := by
  have : (push π).Additive := (pullPushAdj π).right_adjoint_additive
  infer_instance

/-! ### The objects `𝒪[n]` of `D^b_coh` -/

/-- `𝒪_X[n]` as an object of `D^b_coh(X)`.  An abbreviation, so that a morphism between two of them
is composed with the morphisms of `D(𝒪_X)` between shifts of `𝒪_X`. -/
abbrev structureShiftDb (X : AlgebraicSpaces B S hS) (n : ℤ) :
    (DbCoh X).FullSubcategory :=
  ⟨(structureObj X)⟦n⟧, (DbCoh X).le_shift n _ (dbCoh_structureObj X)⟩

/-- `Lπ^*(𝒪_P[n]) ≅ 𝒪_C[n]` in `D^b_coh(C)`. -/
def pullStructureShiftIso (n : ℤ) :
    (pullDb π hpull).obj (structureShiftDb P n) ≅ structureShiftDb C n :=
  (DbCoh C).isoMk (((pull π).commShiftIso n).app (structureObj P) ≪≫
    (shiftFunctor (D B S hS C) n).mapIso (pullStructureIso π))

/-- The endomorphism of `𝒪_C[n]` induced by an endomorphism `s` of `𝒪_P[n]` is `Lπ^*s`, conjugated
by `Lπ^*(𝒪_P[n]) ≅ (Lπ^*𝒪_P)[n] ≅ 𝒪_C[n]`. -/
theorem indHom_pullStructureShiftIso_hom {n : ℤ} (s : structureShiftDb P n ⟶ structureShiftDb P n) :
    (indHom (pullStructureShiftIso π hpull) s).hom =
      ((shiftFunctor (D B S hS C) n).map (pullStructureIso π).inv ≫
        ((pull π).commShiftIso n).inv.app (structureObj P)) ≫ (pull π).map s.hom ≫
          ((pull π).commShiftIso n).hom.app (structureObj P) ≫
            (shiftFunctor (D B S hS C) n).map (pullStructureIso π).hom :=
  rfl

/-- `Hom(𝒪_P[n], 𝒪_P[m]) = 0` for `n ≠ m`, if `Hom(𝒪_P, 𝒪_P[k]) = 0` for `k ≠ 0`. -/
theorem hom_structureShiftDb_eq_zero
    (hext : ∀ k : ℤ, k ≠ 0 → ∀ g : structureObj P ⟶ (structureObj P)⟦k⟧, g = 0) (n m : ℤ)
    (h : n ≠ m) (g : structureShiftDb P n ⟶ structureShiftDb P m) : g = 0 := by
  ext
  let e := (shiftFunctorAdd' (D B S hS P) (m - n) n m (by lia)).app (structureObj P)
  obtain ⟨g₀, hg₀⟩ := (shiftFunctor (D B S hS P) n).map_surjective (g.hom ≫ e.hom)
  rw [hext (m - n) (sub_ne_zero.mpr h.symm) g₀, Functor.map_zero] at hg₀
  have hg : g.hom = (g.hom ≫ e.hom) ≫ e.inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hg, ← hg₀, zero_comp]
  rfl

/-- Every endomorphism of `𝒪_C[n]` is induced by an endomorphism of `𝒪_P[n]`, if every
endomorphism of `𝒪_C` is the pullback of one of `𝒪_P`. -/
theorem exists_indHom_structureShiftDb
    (hend : ∀ t : structureObj C ⟶ structureObj C, ∃ s : structureObj P ⟶ structureObj P,
      t = (pullStructureIso π).inv ≫ (pull π).map s ≫ (pullStructureIso π).hom)
    (n : ℤ) (t : structureShiftDb C n ⟶ structureShiftDb C n) :
    ∃ s : structureShiftDb P n ⟶ structureShiftDb P n,
      t = indHom (pullStructureShiftIso π hpull) s := by
  obtain ⟨t₀, ht₀⟩ := (shiftFunctor (D B S hS C) n).map_surjective t.hom
  obtain ⟨s₀, rfl⟩ := hend t₀
  refine ⟨ObjectProperty.homMk (s₀⟦n⟧'), ?_⟩
  ext
  have hnat := (pull π).commShiftIso_hom_naturality s₀ n
  rw [indHom_pullStructureShiftIso_hom, ObjectProperty.homMk_hom, reassoc_of% hnat,
    Category.assoc, Iso.inv_hom_id_app_assoc, ← ht₀, Functor.map_comp,
    Functor.map_comp]

/-- `Rπ_*F` is a finite coproduct of objects `𝒪_P[n]` in `D^b_coh(P)`, if it is one in
`D(𝒪_P)`. -/
theorem exists_isColimit_pushDb
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    (F : (DbCoh C).FullSubcategory) :
    ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ)
      (c : ∀ i, structureShiftDb P (n i) ⟶ (pushDb π hpush).obj F),
      Nonempty (IsColimit (Cofan.mk ((pushDb π hpush).obj F) c)) := by
  obtain ⟨ι, hι, n, a, ⟨ha⟩⟩ := hsplit _ (hpush F.obj F.property)
  exact ⟨ι, hι, n, fun i ↦ ObjectProperty.homMk (a i),
    ⟨isColimitOfReflects (DbCoh P).ι ((isColimitMapCoconeCofanMkEquiv (DbCoh P).ι _ _).symm ha)⟩⟩

/-! ### The spherical family `𝒪_C[n]` of `D^b_coh(C)` -/

/-- **The objects `𝒪_C[n]` form a spherical family of `D^b_coh(C)`** (the hypotheses of the twist
theorem on the family, `SphericalTwist.IsSphericalFamily`, from the corresponding facts about
`Hom` groups of `D(𝒪_C)`; the first five fields are the lemmas behind
`SphericalTwist.isSphericalFamily_shift`, applied in `D(𝒪_C)` to objects of `D^b_coh(C)` that are
shifts there). -/
theorem isSphericalFamily_structureShiftDb
    (hE₀ : ∀ t : structureObj C ⟶ structureObj C, t ≠ 0 → IsIso t)
    (θ₀ : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧) (hθ₀ : θ₀ ≠ 0)
    (hθr : ∀ g : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧,
      ∃ t : structureObj C ⟶ structureObj C, g = t ≫ θ₀)
    (hθl : ∀ g : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧,
      ∃ t : structureObj C ⟶ structureObj C, g = θ₀ ≫ t⟦(1 : ℤ)⟧')
    (hEn : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → ∀ g : structureObj C ⟶ (structureObj C)⟦n⟧, g = 0)
    (hfin : ∀ (F : (DbCoh C).FullSubcategory) (n : ℤ),
      ∃ s : Finset (structureShiftDb C n ⟶ F), ∀ b : structureShiftDb C n ⟶ F,
        ∃ k : (structureShiftDb C n ⟶ F) → (structureShiftDb C n ⟶ structureShiftDb C n),
          b = ∑ a ∈ s, k a ≫ a)
    (hbdd : ∀ F : (DbCoh C).FullSubcategory,
      {n : ℤ | ∃ b : structureShiftDb C n ⟶ F, b ≠ 0}.Finite)
    (horth : ∀ F : D B S hS C, DbCoh C F →
      (∀ (n : ℤ) (a : (structureObj C)⟦n⟧ ⟶ F), a = 0) →
        ∀ (n : ℤ) (b : F ⟶ (structureObj C)⟦n⟧), b = 0) :
    IsSphericalFamily (fun n : ℤ ↦ structureShiftDb C n) 1
      (fun j ↦ ObjectProperty.homMk (shiftHom (structureObj C) θ₀ j)) where
  d_ne_zero := one_ne_zero
  isIso_of_ne_zero n t ht := by
    have : IsIso ((DbCoh C).ι.map t) :=
      isIso_shift_of_ne_zero (structureObj C) hE₀ n t.hom fun h0 ↦ ht (by
        ext
        exact h0)
    exact (DbCoh C).fullyFaithfulι.isIso_of_isIso_map t
  θ_ne_zero j h :=
    shiftHom_ne_zero (structureObj C) θ₀ hθ₀ j (congrArg InducedCategory.Hom.hom h)
  exists_comp_θ j g := by
    obtain ⟨t, ht⟩ := exists_comp_shiftHom (structureObj C) θ₀ hθr j g.hom
    exact ⟨ObjectProperty.homMk t, by ext; exact ht⟩
  exists_θ_comp j g := by
    obtain ⟨t, ht⟩ := exists_shiftHom_comp (structureObj C) θ₀ hθl j g.hom
    exact ⟨ObjectProperty.homMk t, by ext; exact ht⟩
  eq_zero j n hn hn' g := by
    ext
    exact hom_shift_eq_zero (structureObj C) 1 hEn j n hn hn' g.hom
  finite := hfin
  bounded := hbdd
  orth F h n b := by
    ext
    exact horth F.obj F.property
      (fun m a ↦ congrArg InducedCategory.Hom.hom (h m (ObjectProperty.homMk a))) n b.hom
  shift n m h := ⟨(DbCoh C).isoMk
    (((DbCoh C).ι.commShiftIso (1 : ℤ)).app (structureShiftDb C n) ≪≫
      ((shiftFunctorAdd' (D B S hS C) n 1 m h).app (structureObj C)).symm)⟩

include hpull hpush in
/-- **The objects `𝒪_C[n]` of a spherical fibre form a spherical family of `D^b_coh(C)`**: for
`IsSphericalFibre π` with `D^b_coh(P)` semisimple generated by `𝒪_P`, and a generator `θ₀` of
`Hom(𝒪_C, 𝒪_C[1])`; the finiteness of the `Hom` groups comes from `Lπ^* ⊣ Rπ_*`. -/
theorem IsSphericalFibre.isSphericalFamily_structureShiftDb (hs : IsSphericalFibre π)
    (hext : ∀ k : ℤ, k ≠ 0 → ∀ g : structureObj P ⟶ (structureObj P)⟦k⟧, g = 0)
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    (θ₀ : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧) (hθ₀ : θ₀ ≠ 0)
    (hθr : ∀ g : structureObj C ⟶ (structureObj C)⟦(1 : ℤ)⟧,
      ∃ t : structureObj C ⟶ structureObj C, g = t ≫ θ₀) :
    IsSphericalFamily (fun n : ℤ ↦ structureShiftDb C n) 1
      (fun j ↦ ObjectProperty.homMk (shiftHom (structureObj C) θ₀ j)) := by
  have hvan := hom_structureShiftDb_eq_zero (P := P) hext
  have hdec := exists_isColimit_pushDb π hpush hsplit
  exact Elliptic.isSphericalFamily_structureShiftDb hs.isIso_of_ne_zero θ₀ hθ₀ hθr
    (exists_eq_comp_shift_of_exists_eq_comp θ₀ hθr) hs.eq_zero
    (finite_of_adjunction (pullPushDbAdj π hpull hpush) (pullStructureShiftIso π hpull) hvan hdec)
    (bounded_of_adjunction (pullPushDbAdj π hpull hpush) (pullStructureShiftIso π hpull) hvan hdec)
    hs.orth

/-! ### The twist on `D^b_coh(C)` -/

variable (hG : ∀ F, DbCoh C F →
    DbCoh C ((transformOver π π (structureObj (pullback π π))).obj F))
  (hT : ∀ F, DbCoh C F → DbCoh C ((transformOver π π (diagCone π)).obj F))

/-- A natural transformation `Lπ^*Rπ_* ⟶ Φ_𝒪`, on `D^b_coh(C)`. -/
def structureLiftDb
    (lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π))) :
    pushDb π hpush ⋙ pullDb π hpull ⟶
      Mates.resFunctor (transformOver π π (structureObj (pullback π π))) hG where
  app F := ObjectProperty.homMk (lam.app F.obj)
  naturality F F' φ := by
    ext
    exact lam.naturality φ.hom

/-- If `lam : Lπ^*Rπ_* ⟶ Φ_𝒪` is an isomorphism on `D_qc(C)`, so is its restriction to
`D^b_coh(C)`. -/
theorem isIso_structureLiftDb_app
    (lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π)))
    (hiso : ∀ F : D B S hS C, Dqc C F → IsIso (lam.app F)) (A : (DbCoh C).FullSubcategory) :
    IsIso ((structureLiftDb π hpull hpush hG lam).app A) := by
  have : IsIso ((DbCoh C).ι.map ((structureLiftDb π hpull hpush hG lam).app A)) :=
    hiso A.obj A.property.dqc
  exact (DbCoh C).fullyFaithfulι.isIso_of_isIso_map _

include hpull hpush hG in
/-- **The twist `Φ_{C_π}` is an equivalence of `D^b_coh(C)`** (GL26 Theorem 1.7, the fibre
statement): for `π : C ⟶ P` proper with `IsSphericalFibre π`, such that `Lπ^*`, `Rπ_*`, `Φ_𝒪` and
`Φ_{C_π}` preserve `D^b_coh`, the counit of `Lπ^* ⊣ Rπ_*` lifts to an isomorphism
`Lπ^*Rπ_* ≅ Φ_𝒪` on `D_qc(C)`, `D^b_coh(P)` is semisimple generated by `𝒪_P`, an object `F` of
`D^b_coh(C)` with `Hom(F, 𝒪_C[n]) = 0` for all `n` has `Hom(𝒪_C[n], F) = 0` for all `n`, and the
restriction of `Φ_{C_π}` to `D^b_coh(C)` has a left and a right adjoint, that restriction is an
equivalence. -/
theorem isEquivalence_resFunctor_diagCone
    (hπ : IsProperHom π)
    (lam : push π ⋙ pull π ⟶ transformOver π π (structureObj (pullback π π)))
    (hlam : lam ≫ structureEval π = (pullPushAdj π).counit)
    (hiso : ∀ F : D B S hS C, Dqc C F → IsIso (lam.app F))
    (hs : IsSphericalFibre π)
    (hext : ∀ k : ℤ, k ≠ 0 → ∀ g : structureObj P ⟶ (structureObj P)⟦k⟧, g = 0)
    (hsplit : ∀ V : D B S hS P, DbCoh P V →
      ∃ (ι : Type) (_ : Finite ι) (n : ι → ℤ) (a : ∀ i, (structureObj P)⟦n i⟧ ⟶ V),
        Nonempty (IsColimit (Cofan.mk V a)))
    (hto : ∀ F : D B S hS C, DbCoh C F →
      (∀ (n : ℤ) (b : F ⟶ (structureObj C)⟦n⟧), b = 0) →
        ∀ (n : ℤ) (a : (structureObj C)⟦n⟧ ⟶ F), a = 0)
    [(Mates.resFunctor (transformOver π π (diagCone π)) hT).IsLeftAdjoint]
    [(Mates.resFunctor (transformOver π π (diagCone π)) hT).IsRightAdjoint] :
    (Mates.resFunctor (transformOver π π (diagCone π)) hT).IsEquivalence := by
  rw [structureEval_eq] at hlam
  obtain ⟨θ₀, hθ₀, hθr⟩ := hs.exists_generator
  have hτ : ∀ A, DbCoh C A → IsIso ((diagTrans π).app A) := fun A hA ↦
    isIso_diagTrans_app π hπ hA.dqc
  have := isIso_structureLiftDb_app π hpull hpush hG lam hiso
  exact isEquivalence_resFunctor_of_twist (DbCoh C) hG hT
    (transformOverMap π π (structureUnit (pullback.diagonal π)))
    (transformOverMap π π (structureConeMor₂ (pullback.diagonal π)))
    (transformOverMap π π (structureConeMor₃ (pullback.diagonal π)) ≫
      (spanTransformShiftIso (pullback.fst π π) (pullback.snd π π)
        (structureObj (pullback π π)) 1).hom)
    (diagTrans π) hτ
    (fun A _ ↦ by
      simp only [transformOverMap_eq]
      exact spanTransform_distinguished (pullback.fst π π) (pullback.snd π π) _
        (mk_structureUnit_distinguished (pullback.diagonal π)) A)
    (pullPushDbAdj π hpull hpush) (structureLiftDb π hpull hpush hG lam)
    (fun A ↦ by
      apply (DbCoh C).ι.map_injective
      rw [map_pullPushDbAdj_counit_app]
      exact (congrArg (lam.app A.obj ≫ ·)
        (resEval_app_hom (DbCoh C) hG _ (diagTrans π) A)).trans (NatTrans.congr_app hlam A.obj))
    (pullStructureShiftIso π hpull)
    (hom_structureShiftDb_eq_zero hext) (exists_indHom_structureShiftDb π hpull hs.end_surjective)
    (exists_isColimit_pushDb π hpush hsplit)
    (hs.isSphericalFamily_structureShiftDb π hpull hpush hext hsplit θ₀ hθ₀ hθr)
    (fun F hF n a ↦ by
      ext
      exact hto F.obj F.property
        (fun m b ↦ congrArg InducedCategory.Hom.hom (hF m (ObjectProperty.homMk b))) n a.hom)

end DCAG.Examples.Elliptic
