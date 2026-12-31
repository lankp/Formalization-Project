/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentPullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Quadruple

/-!
# Equivalence of quadruples of different degrees

Let `𝒜` be a graded algebra on a scheme `S` and `T` a scheme over `S`.  Two quadruples over
`T` of degrees `d` and `d'` are compatible at `(a, a')`, where `a d = a' d'`, if there is an
isomorphism `L^{⊗ a} ≅ (L')^{⊗ a'}` that carries the restriction of `ψ` to that of `ψ'`.  They are
equivalent if they are compatible at `(d', d)`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.IsScaledPair`: the common multiples of a
  pair of integers.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt`: compatibility at `(a, a')`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.Equivalent`: equivalence.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Twisting.epi_app_of_pos`: the graded map of a
  quadruple is surjective in positive degrees.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.CompatibleAt.mul_left`: compatibility at
  `(a, a')` implies that at `(k a, k a')`.

## References

* [Stacks Project, Tag 01NW](https://stacks.math.columbia.edu/tag/01NW)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

/-- The tensor product of two epimorphisms of sheaves of modules on a ringed space is an
epimorphism. -/
theorem epi_tensorHom (Z : RingedSpace.{u, u})
    {M M' N N' : SheafOfModules.{u} (structureRingSheaf Z)}
    (φ : M ⟶ M') (χ : N ⟶ N') [Epi φ] [Epi χ] :
    Epi (φ ⊗ₘ χ) := by
  have comparison : (φ ⊗ₘ χ) =
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).map φ).app N ≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf).obj M').map χ :=
    (DCAG.SheafOfModules.Strict.tensorHom_eq_sheafifyMap Z.presheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf).property φ χ).trans
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Z.sheaf φ χ).symm
  rw [comparison]
  exact DCAG.SheafOfModules.TensorPresentations.tensorSheafMapOnSite_epi Z.presheaf
    (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf).property φ χ
    (leftEpi := ‹Epi φ›) (rightEpi := ‹Epi χ›)

/-- If `u ≫ v` is an epimorphism, so is `v`. -/
private theorem epi_of_epi_comp {C : Type*} [Category C] {X Y Z : C} {u : X ⟶ Y} {v : Y ⟶ Z}
    (h : Epi (u ≫ v)) : Epi v := by
  have := h
  exact epi_of_epi u v

section Epi

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- The multiplication `L^{⊗ i} ⊗ L^{⊗ j} ⟶ L^{⊗ (i + j)}` is an isomorphism. -/
theorem isIso_mulSheaf_laurent (i j : ℤ) :
    IsIso (SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j) := by
  rw [mulSheaf_laurent]
  exact (mulIso L i j).isIso_hom

/-- The multiplication `L^{⊗ i} ⊗ L^{⊗ j} ⟶ L^{⊗ (i + j)}` is an epimorphism. -/
theorem epi_mulSheaf_laurent (i j : ℤ) :
    Epi (SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j) :=
  @IsIso.epi_of_iso _ _ _ _ _ (isIso_mulSheaf_laurent i j)

/-- If `ψ` is surjective in the degrees `i` and `j`, it is so in degree `i + j`. -/
theorem Twisting.epi_app_add (ψ : Twisting f A d L) {i j : ℤ}
    (hi : Epi (ψ.app i)) (hj : Epi (ψ.app j)) : Epi (ψ.app (i + j)) := by
  have htens : Epi (MonoidalCategoryStruct.tensorHom (ψ.app i) (ψ.app j)) := by
    have := hi
    have := hj
    exact epi_tensorHom T.toRingedSpace _ _
  have hlhs : Epi (MonoidalCategoryStruct.tensorHom (ψ.app i) (ψ.app j) ≫
      (laurent L).mulSheaf i j) := epi_comp' htens (epi_mulSheaf_laurent i j)
  rw [ψ.app_mul i j] at hlhs
  exact epi_of_epi_comp (epi_of_epi_comp hlhs)

/-- If `ψ` is surjective in degree one, it is so in every positive degree. -/
theorem Twisting.epi_app_of_pos (ψ : Twisting f A d L) (h1 : Epi (ψ.app 1)) {n : ℤ}
    (hn : 0 < n) : Epi (ψ.app n) := by
  have key : ∀ k : ℕ, Epi (ψ.app ((k : ℤ) + 1)) := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
        have hc : ((k + 1 : ℕ) : ℤ) + 1 = ((k : ℤ) + 1) + 1 := by push_cast; ring
        rw [hc]
        exact ψ.epi_app_add ih h1
  have hk : n = ((n - 1).toNat : ℤ) + 1 := by lia
  rw [hk]
  exact key _

end Epi

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d d' : ℤ}

/-- The pair `(p, q)` is a multiple `(n a, n a')` of the pair `(a, a')`. -/
def IsScaledPair (a a' p q : ℤ) : Prop := ∃ n : ℤ, p = n * a ∧ q = n * a'

namespace IsScaledPair

/-- The pair `(0, 0)` is a multiple of every pair. -/
theorem zero (a a' : ℤ) : IsScaledPair a a' 0 0 := ⟨0, (zero_mul a).symm, (zero_mul a').symm⟩

/-- The sum of two multiples of a pair is a multiple of the pair. -/
theorem add {a a' p q p' q' : ℤ} (h : IsScaledPair a a' p q) (h' : IsScaledPair a a' p' q') :
    IsScaledPair a a' (p + p') (q + q') := by
  obtain ⟨n, hp, hq⟩ := h
  obtain ⟨n', hp', hq'⟩ := h'
  exact ⟨n + n', by rw [hp, hp']; ring, by rw [hq, hq']; ring⟩

/-- A multiple of `(k a, k a')` is a multiple of `(a, a')`. -/
theorem of_mul_left {a a' p q : ℤ} (k : ℤ) (h : IsScaledPair (k * a) (k * a') p q) :
    IsScaledPair a a' p q := by
  obtain ⟨n, hp, hq⟩ := h
  exact ⟨n * k, by rw [hp]; ring, by rw [hq]; ring⟩

/-- If `(p, q)` is a multiple of `(a, a')` and `a d = a' d'`, then `p d = q d'`. -/
theorem degree_eq {a a' p q : ℤ} (h : IsScaledPair a a' p q) {d d' : ℤ}
    (hm : a * d = a' * d') : p * d = q * d' := by
  obtain ⟨n, hp, hq⟩ := h
  subst hp
  subst hq
  calc n * a * d = n * (a * d) := by ring
    _ = n * (a' * d') := by rw [hm]
    _ = n * a' * d' := by ring

end IsScaledPair

/-- Two quadruples of degrees `d` and `d'` are compatible at `(a, a')`, where `a d = a' d'`, if
there is an isomorphism `L^{⊗ a} ≅ (L')^{⊗ a'}` that carries `ψ` to `ψ'` in the degrees divisible by
`a d`.  It is given by the isomorphisms `L^{⊗ n a} ≅ (L')^{⊗ n a'}` for all integers `n`, which are
multiplicative and unital. -/
def CompatibleAt (P : Quadruple f A d) (Q : Quadruple f A d') (a a' : ℤ) : Prop :=
  ∃ hm : a * d = a' * d',
    ∃ γ : ∀ p q : ℤ, IsScaledPair a a' p q → ((laurent P.L).piece p ≅ (laurent Q.L).piece q),
      (∀ (p q p' q' : ℤ) (h : IsScaledPair a a' p q) (h' : IsScaledPair a a' p' q'),
          MonoidalCategoryStruct.tensorHom (γ p q h).hom (γ p' q' h').hom ≫
              (laurent Q.L).mulSheaf q q' =
            (laurent P.L).mulSheaf p p' ≫ (γ (p + p') (q + q') (h.add h')).hom) ∧
        SheafOfModules.GradedAlgebra.oneHom (laurent P.L) ≫
            (γ 0 0 (IsScaledPair.zero a a')).hom =
          SheafOfModules.GradedAlgebra.oneHom (laurent Q.L) ∧
          ∀ (p q : ℤ) (h : IsScaledPair a a' p q),
            P.twisting.app p ≫ (γ p q h).hom =
              (pullbackFunctor (ringedSpaceHom f)).map
                  (eqToHom (congrArg A.piece (h.degree_eq hm))) ≫
                Q.twisting.app q

/-- Two quadruples of degrees `d` and `d'` are equivalent if they are compatible at `(d', d)`
([Stacks, Tag 01NS]). -/
def Equivalent (P : Quadruple f A d) (Q : Quadruple f A d') : Prop :=
  CompatibleAt P Q d' d

variable {P : Quadruple f A d} {Q : Quadruple f A d'}

/-- If two quadruples are compatible at `(a, a')`, they are so at `(k a, k a')`. -/
theorem CompatibleAt.mul_left {a a' : ℤ} (h : CompatibleAt P Q a a') (k : ℤ) :
    CompatibleAt P Q (k * a) (k * a') := by
  obtain ⟨hm, γ, hmul, hone, hψ⟩ := h
  refine ⟨?_, fun p q hpq ↦ γ p q (hpq.of_mul_left k), fun p q p' q' h h' ↦ hmul p q p' q' _ _,
    hone, fun p q h ↦ hψ p q _⟩
  calc k * a * d = k * (a * d) := by ring
    _ = k * (a' * d') := by rw [hm]
    _ = k * a' * d' := by ring

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple
