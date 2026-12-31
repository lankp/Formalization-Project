/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.Basic

/-!
# The pullback of the integral tensor powers of an invertible module

Let `k : T' ⟶ T` be a morphism of schemes and `L` an invertible module on `T`.  There are
isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` for all integers `n`, compatible with
`L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pullbackModule`: the module `k^*L`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pieceIso`: the isomorphisms.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.mulIso`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.succIso`,
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.oneIsoL` and
  `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.reindexIso`: the multiplication of
  the tensor powers, the isomorphisms `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}` and `L^{⊗ 1} ≅ L`, and those
  given by equal degrees.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback.pieceIso_succIso`: the
  compatibility.

## Implementation notes

In negative degrees the tensor powers are defined by a quasi-inverse of `- ⊗ L`, with which
pullback does not commute by definition.  Hence the isomorphisms for `n < 0` are defined by
descending recursion, by the equivalence `- ⊗ k^*L`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe v u w

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback

section Bridge

open DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] DCAG.SheafOfModules.Strict.monoidalCategory

/-- The left unit isomorphism of the tensor product sheaf is the left unitor. -/
theorem bridge_leftUnitor (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductLeftUnitor O hO M).hom = (λ_ M).hom := by
  rw [tensorProductLeftUnitor_eq_comparison]
  exact Strict.leftUnitor_hom_aux O hO M

/-- The right unit isomorphism of the tensor product sheaf is the right unitor. -/
theorem bridge_rightUnitor (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductRightUnitor O hO M).hom = (ρ_ M).hom := by
  rw [tensorProductRightUnitor_eq_comparison]
  exact Strict.rightUnitor_hom_aux O hO M

/-- The associativity isomorphism of the tensor product sheaf is the associator. -/
theorem bridge_associator
    (M N P : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductAssociator O hO M N P).hom = (α_ M N P).hom :=
  tensorProductAssociator_eq_comparison O hO M N P

/-- The tensor product sheaf of two isomorphisms is their tensor product in the monoidal category.
-/
theorem bridge_tensorIso
    {M M' N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)}
    (a : M ≅ M') (b : N ≅ N') :
    (Invertible.tensorProductIso O hO a b).hom = a.hom ⊗ₘ b.hom :=
  sheafifyTensorHom_eq_comparison O hO a.hom b.hom

/-- The tensor product sheaf of an identity and an isomorphism is a left whiskering. -/
theorem bridge_tensorIso_left
    (M : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO))
    {N N' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (b : N ≅ N') :
    (Invertible.tensorProductIso O hO (Iso.refl M) b).hom = M ◁ b.hom :=
  (bridge_tensorIso O hO (Iso.refl M) b).trans (MonoidalCategory.id_tensorHom M b.hom)

/-- The tensor product sheaf of an isomorphism and an identity is a right whiskering. -/
theorem bridge_tensorIso_right
    {M M' : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (a : M ≅ M')
    (N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (Invertible.tensorProductIso O hO a (Iso.refl N)).hom = a.hom ▷ N :=
  (bridge_tensorIso O hO a (Iso.refl N)).trans (MonoidalCategory.tensorHom_id a.hom N)

/-- The functor `- ⊗ X` on tensor product sheaves acts on morphisms by right whiskering. -/
theorem bridge_tensorRight
    {M N : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)} (g : M ⟶ N)
    (X : SheafOfModules.{w} (TensorSheafification.structureSheaf O hO)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, w, w}
        ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).flip.obj
          (X))).map g = g ▷ X :=
  sheafifyWhiskerRight_eq_comparison O hO g X

end Bridge

section MonoidalStep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The step from the degrees `(n, m)` and `(m, 1)` to `(n, m + 1)` in a proof of multiplicativity,
in an arbitrary monoidal category. -/
theorem monoidalStep {A B D A' B' D' M N R S : C}
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (p : B' ⊗ D' ⟶ M) (q : A' ⊗ B' ⟶ N) (s : A' ⊗ M ⟶ R) (t : N ⊗ D' ⟶ S) (u : S ⟶ R)
    (h : ((α_ A' B' D').hom ≫ (A' ◁ p)) ≫ s = ((q ▷ D') ≫ t) ≫ u) :
    (α_ A B D).hom ≫ (A ◁ ((b ⊗ₘ d) ≫ p)) ≫ (a ▷ M) ≫ s =
      ((a ⊗ₘ b) ▷ D) ≫ (q ▷ D) ≫ (N ◁ d) ≫ t ≫ u := by
  have h' : (q ▷ D') ≫ t ≫ u = (α_ A' B' D').hom ≫ (A' ◁ p) ≫ s := by
    simp only [← Category.assoc]
    exact h.symm
  have hL : (α_ A B D).hom ≫ (A ◁ ((b ⊗ₘ d) ≫ p)) ≫ (a ▷ M) ≫ s =
      (α_ A B D).hom ≫ (a ⊗ₘ (b ⊗ₘ d)) ≫ (A' ◁ p) ≫ s := by
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc a p, ← reassoc_of% (tensorHom_def' a (b ⊗ₘ d))]
  have hR : ((a ⊗ₘ b) ▷ D) ≫ (q ▷ D) ≫ (N ◁ d) ≫ t ≫ u =
      ((a ⊗ₘ b) ⊗ₘ d) ≫ (q ▷ D') ≫ t ≫ u := by
    rw [← whisker_exchange_assoc q d, ← reassoc_of% (tensorHom_def (a ⊗ₘ b) d)]
  rw [hL, hR, h', reassoc_of% (MonoidalCategory.associator_naturality a b d)]

end MonoidalStep

section SchemeBridge

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {X : Scheme.{u}}

/-- On a scheme, the functor `- ⊗ Z` acts on morphisms by right whiskering. -/
theorem tensorRight_map {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)}
    (g : M ⟶ N) (Z : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj Z).map g = g ▷ Z :=
  bridge_tensorRight _ _ g Z

/-- On a scheme, the functor `- ⊗ Z` acts on isomorphisms by right whiskering. -/
theorem tensorRight_mapIso {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)}
    (e : M ≅ N) (Z : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).flip.obj Z).mapIso e).hom =
      e.hom ▷ Z :=
  bridge_tensorRight _ _ e.hom Z

end SchemeBridge

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory
attribute [local instance] DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor
attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf

variable {T' T : Scheme.{u}} (k : T' ⟶ T)
  (L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

/-- For an invertible module `L`, the functor `- ⊗ L` is an equivalence. -/
instance isEquivalenceTensorRight :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T.toRingedSpace.presheaf, T.toRingedSpace.IsSheaf⟩).flip.obj L).IsEquivalence :=
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor _ _ _

/-- Two morphisms that agree after right whiskering by an invertible module are equal. -/
theorem eq_of_whiskerRight_eq {M N : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
    (X : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))
    [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) X]
    {g g' : M ⟶ N} (h : g ▷ X = g' ▷ X) : g = g' :=
  (isEquivalenceTensorRight X).faithful.map_injective
    ((tensorRight_map (X := T) g X).trans (h.trans (tensorRight_map (X := T) g' X).symm))

/-- The pullback `k^*L`. -/
abbrev pullbackModule : SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace) :=
  (pullbackFunctor (ringedSpaceHom k)).obj L

/-- The isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`. -/
abbrev PieceCmp (n : ℤ) : Type u :=
  (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n) ≅
    (laurent (pullbackModule k L)).piece n

/-- The isomorphism `k^*(L^{⊗ n} ⊗ L) ≅ k^*(L^{⊗ n}) ⊗ k^*L`. -/
abbrev splitIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n ⊗ L) ≅
      (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n) ⊗ pullbackModule k L :=
  asIso (pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L)

/-- The isomorphism `k^*(L^{⊗ (n + 1)}) ≅ k^*(L^{⊗ n}) ⊗ k^*L`. -/
def climbIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece (n + 1)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
        (pullbackModule k L)).obj
          ((pullbackFunctor (ringedSpaceHom k)).obj ((laurent L).piece n)) :=
  (pullbackFunctor (ringedSpaceHom k)).mapIso
      (tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n).symm ≪≫
    splitIso k L n

/-- The isomorphism in degree `n + 1` given by one in degree `n`. -/
def succStep (n : ℤ) (φ : PieceCmp k L n) : PieceCmp k L (n + 1) :=
  climbIso k L n ≪≫
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
      (pullbackModule k L)).mapIso φ ≪≫
    tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T') (pullbackModule k L) n

/-- The isomorphism in degree `n` given by one in degree `n + 1`: the one that corresponds to it
under the equivalence `- ⊗ k^*L`. -/
def predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) : PieceCmp k L n :=
  ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
      (pullbackModule k L)).preimageIso
    ((climbIso k L n).symm ≪≫ ψ ≪≫
      (tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T')
        (pullbackModule k L) n).symm)

/-- The tensor product of `predStep k L n ψ` with `k^*L`. -/
private theorem mapIso_predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
        (pullbackModule k L)).mapIso (predStep k L n ψ) =
      (climbIso k L n).symm ≪≫ ψ ≪≫
        (tensorPowerSuccIso T'.toRingedSpace.presheaf (isSheafStruct T')
          (pullbackModule k L) n).symm :=
  Iso.ext (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
    (pullbackModule k L)).map_preimage _)

/-- Conjugation by two isomorphisms and then by their inverses is the identity. -/
theorem iso_conj_left {C : Type*} [Category C] {A B D E : C}
    (a : A ≅ B) (b : E ≅ D) (g : A ≅ D) : a ≪≫ (a.symm ≪≫ g ≪≫ b.symm) ≪≫ b = g := by
  ext; simp

/-- The construction `succStep` is left inverse to `predStep`. -/
@[simp] theorem succStep_predStep (n : ℤ) (ψ : PieceCmp k L (n + 1)) :
    succStep k L n (predStep k L n ψ) = ψ := by
  simp only [succStep, mapIso_predStep]
  exact iso_conj_left _ _ _

/-- The isomorphism in degree `0`: `k^*𝒪_T ≅ 𝒪_{T'}`. -/
def zeroCmp : PieceCmp k L 0 :=
  letI e : (pullbackFunctor (ringedSpaceHom k)).obj
        (𝟙_ (SheafOfModules.{u} (structureRingSheaf T.toRingedSpace))) ≅
      𝟙_ (SheafOfModules.{u} (structureRingSheaf T'.toRingedSpace)) :=
    asIso (pullbackUnitComparison (ringedSpaceHom k))
  e

/-- The isomorphisms in nonnegative degrees, by recursion. -/
def pieceIsoNat : (j : ℕ) → PieceCmp k L (j : ℤ)
  | 0 => zeroCmp k L
  | j + 1 => succStep k L (j : ℤ) (pieceIsoNat j)

/-- The isomorphisms in negative degrees, by recursion. -/
def pieceIsoNeg : (j : ℕ) → PieceCmp k L (Int.negSucc j)
  | 0 => predStep k L (Int.negSucc 0) (zeroCmp k L)
  | j + 1 => predStep k L (Int.negSucc (j + 1)) (pieceIsoNeg j)

/-- The isomorphism `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}`, for every integer `n`. -/
def pieceIso : (n : ℤ) → PieceCmp k L n
  | Int.ofNat j => pieceIsoNat k L j
  | Int.negSucc j => pieceIsoNeg k L j

/-- In degree `j ≥ 0`, the isomorphism is `pieceIsoNat k L j`. -/
@[simp] theorem pieceIso_ofNat (j : ℕ) : pieceIso k L (j : ℤ) = pieceIsoNat k L j := rfl

/-- In degree `-(j + 1)`, the isomorphism is `pieceIsoNeg k L j`. -/
@[simp] theorem pieceIso_negSucc (j : ℕ) :
    pieceIso k L (Int.negSucc j) = pieceIsoNeg k L j := rfl

/-- The isomorphism in degree `n + 1` is given by that in degree `n`. -/
theorem pieceIso_succ (n : ℤ) : pieceIso k L (n + 1) = succStep k L n (pieceIso k L n) := by
  match n with
  | Int.ofNat j => rfl
  | Int.negSucc 0 => exact (succStep_predStep k L (Int.negSucc 0) (zeroCmp k L)).symm
  | Int.negSucc (j + 1) =>
      exact (succStep_predStep k L (Int.negSucc (j + 1)) (pieceIsoNeg k L j)).symm

section Ascribed

/-- The multiplication `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}`. -/
abbrev mulIso (n m : ℤ) :
    (laurent L).piece n ⊗ (laurent L).piece m ≅ (laurent L).piece (n + m) :=
  coherentMulIso T.toRingedSpace.presheaf (isSheafStruct T) L n m

/-- The isomorphism `L^{⊗ n} ≅ L^{⊗ m}` for `n = m`. -/
abbrev reindexIso {n m : ℤ} (h : n = m) : (laurent L).piece n ≅ (laurent L).piece m :=
  tensorPowerReindex T.toRingedSpace.presheaf (isSheafStruct T) L h

/-- The isomorphism `L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
abbrev succIso (n : ℤ) : (laurent L).piece n ⊗ L ≅ (laurent L).piece (n + 1) :=
  tensorPowerSuccIso T.toRingedSpace.presheaf (isSheafStruct T) L n

/-- The isomorphism `L^{⊗ 1} ≅ L`. -/
abbrev oneIsoL : (laurent L).piece 1 ≅ L :=
  tensorPowerOneIso T.toRingedSpace.presheaf (isSheafStruct T) L

/-- The isomorphism `L^{⊗ 1} ≅ L` is the left unitor. -/
theorem oneIsoL_eq_leftUnitor : (oneIsoL L).hom = (λ_ L).hom :=
  bridge_leftUnitor _ _ L

/-- The right unitor, with the unit as the tensor power `L^{⊗ 0}`. -/
abbrev rightUnitorZero (A : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)) :
    A ⊗ (laurent L).piece 0 ≅ A :=
  ρ_ A

/-- The multiplication by `L^{⊗ 0}` on the right is the right unitor. -/
theorem mulIso_zero_right (n : ℤ) :
    (mulIso L n 0).hom ≫ (reindexIso L (Int.add_zero n)).hom =
      (rightUnitorZero L ((laurent L).piece n)).hom :=
  (congrArg Iso.hom (coherentMulIso_zero_right T.toRingedSpace.presheaf (isSheafStruct T) L
    n)).trans (bridge_rightUnitor _ _ _)

/-- The multiplication by `L^{⊗ 1}` on the right is `succIso`. -/
theorem mulIso_one_right (n : ℤ) :
    (mulIso L n 1).hom = ((laurent L).piece n ◁ (oneIsoL L).hom) ≫ (succIso L n).hom := by
  refine (congrArg Iso.hom (coherentMulIso_one_right T.toRingedSpace.presheaf
    (isSheafStruct T) L n)).trans ?_
  exact congrArg (fun z ↦ z ≫ (succIso L n).hom)
    (bridge_tensorIso_left T.toRingedSpace.presheaf (isSheafStruct T) ((laurent L).piece n)
      (oneIsoL L))

/-- The multiplication of the tensor powers is associative. -/
theorem mulIso_assoc (n m j : ℤ) :
    ((mulIso L n m).hom ▷ (laurent L).piece j) ≫ (mulIso L (n + m) j).hom =
      (α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece j)).hom ≫
        ((laurent L).piece n ◁ (mulIso L m j).hom) ≫ (mulIso L n (m + j)).hom ≫
          (reindexIso L (Int.add_assoc n m j).symm).hom := by
  have h := congrArg Iso.hom (coherentMulIso_assoc T.toRingedSpace.presheaf (isSheafStruct T) L
    n m j)
  refine (congrArg (fun morphism ↦ morphism ≫ (mulIso L (n + m) j).hom)
    (bridge_tensorIso_right T.toRingedSpace.presheaf (isSheafStruct T)
      (mulIso L n m) ((laurent L).piece j)).symm).trans (h.trans ?_)
  refine (congrArg (fun morphism ↦ morphism ≫ _ ≫ _ ≫ _)
    (bridge_associator T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece j))).trans ?_
  exact congrArg (fun morphism ↦ _ ≫ morphism ≫ _ ≫ _)
    (bridge_tensorIso_left T.toRingedSpace.presheaf (isSheafStruct T)
      ((laurent L).piece n) (mulIso L m j))

/-- The multiplication in the degrees `n` and `m + 1`, in terms of those in the degrees `n`, `m` and
`1`. -/
theorem mulIso_assoc_one (n m : ℤ) :
    ((α_ ((laurent L).piece n) ((laurent L).piece m) ((laurent L).piece 1)).hom ≫
          ((laurent L).piece n ◁ (mulIso L m 1).hom)) ≫ (mulIso L n (m + 1)).hom =
      (((mulIso L n m).hom ▷ (laurent L).piece 1) ≫ (mulIso L (n + m) 1).hom) ≫
        (reindexIso L (Int.add_assoc n m 1).symm).inv := by
  refine (Iso.eq_comp_inv _).mpr ?_
  have h := mulIso_assoc L n m 1
  simp only [Category.assoc] at h ⊢
  exact h.symm

/-- The multiplication of the Laurent algebra, as a morphism from the tensor product sheaf, is
`mulIso`. -/
theorem mulHom_laurent (n m : ℤ) : mulHom (laurent L) n m = (mulIso L n m).hom := by
  refine tensor_hom_ext (fun U x y ↦ ?_)
  rw [mulHom_tmul]
  exact mulBilinear_app T.toRingedSpace.presheaf (isSheafStruct T) L n m U x y

/-- The form of `mulHom_laurent` for `SheafOfModules.GradedAlgebra.mulSheaf`. -/
theorem mulSheaf_laurent (n m : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent L) n m = (mulIso L n m).hom :=
  mulHom_laurent L n m

end Ascribed

section Multiplicativity

/-- The isomorphisms `k^*(L^{⊗ n}) ≅ (k^*L)^{⊗ n}` are compatible with
`L^{⊗ n} ⊗ L ≅ L^{⊗ (n + 1)}`. -/
theorem pieceIso_succIso (n : ℤ) :
    (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ (pieceIso k L (n + 1)).hom =
      pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L ≫
        ((pieceIso k L n).hom ▷ pullbackModule k L) ≫
          (succIso (pullbackModule k L) n).hom := by
  rw [pieceIso_succ]
  change (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫
      (((pullbackFunctor (ringedSpaceHom k)).map (succIso L n).inv ≫
            pullbackTensorComparison (ringedSpaceHom k) ((laurent L).piece n) L) ≫
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
      ⟨T'.toRingedSpace.presheaf, T'.toRingedSpace.IsSheaf⟩).flip.obj
                (pullbackModule k L)).mapIso (pieceIso k L n)).hom ≫
            (succIso (pullbackModule k L) n).hom)) = _
  rw [tensorRight_mapIso]
  refine Eq.trans (congrArg
    (fun z ↦ (pullbackFunctor (ringedSpaceHom k)).map (succIso L n).hom ≫ z)
    (Category.assoc _ _ _)) ?_
  exact Iso.hom_inv_id_assoc
    ((pullbackFunctor (ringedSpaceHom k)).mapIso (succIso L n)) _

end Multiplicativity

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
