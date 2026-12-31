/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedEdgeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedCoEdge

/-!
# The edge morphism in low degrees

Let `P : A ⥤ B` and `Q : B ⥤ D` be additive functors of abelian categories with enough injectives,
such that `P` is left exact and preserves injective objects. If `RqP(X) = 0` for `1 ≤ q ≤ i`, then
the edge morphism `RⁱQ(P(X)) ⟶ Rⁱ(P ⋙ Q)(X)` is an isomorphism.

Let `I` and `J` be injective resolutions of `X` and `P(X)`, let `K = P(I)`, and let `φ : J ⟶ K` be
compatible with the augmentations. The edge morphism is `Hⁱ(Q(φ))` up to isomorphisms. Since `K` is
exact in the degrees `1, …, i`, there are a morphism `r` in the other direction and homotopies from
`φ ≫ r` and `r ≫ φ` to the identities in these degrees.

## Main definitions

* `DCAG.Cohomology.RightDerivedEdgeIso.JStep`: the morphism `r` in two consecutive degrees and a
  homotopy from `φ ≫ r` to the identity.
* `DCAG.Cohomology.RightDerivedEdgeIso.KStep`: the morphism `r` in two consecutive degrees and a
  homotopy from `r ≫ φ` to the identity.

## Main results

* `DCAG.Cohomology.RightDerivedEdgeIso.isIso_homologyMap_of_exactAt`: if `K` is exact in the degrees
  `1, …, i`, then `Hⁱ(Q(φ))` is an isomorphism.
* `DCAG.Cohomology.RightDerivedEdgeIso.isIso_edge_app`: the statement on the edge morphism.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 0EZA](https://stacks.math.columbia.edu/tag/0EZA)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.Cohomology.RightDerivedEdgeIso

open RightDerivedCoEdge RightDerivedEdge

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D]

/-- The complex `P(I)` for an injective resolution `I`. -/
abbrev mapCplx (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X) :
    CochainComplex B ℕ :=
  (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex

/-- If a complex `C` is exact at `i + 1`, then `Cⁱ ⟶ Cⁱ⁺¹ ⟶ Cⁱ⁺²` is exact. -/
theorem exact_sc_of_exactAt (C : CochainComplex B ℕ) (i : ℕ) (h : C.ExactAt (i + 1)) :
    (ShortComplex.mk _ _ (C.d_comp_d i (i + 1) (i + 2))).Exact :=
  (HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (by simp)
    (by simp only [CochainComplex.next]; rfl)).1 h

/-- If `P` preserves injective objects, then the objects of `P(I)` are injective. -/
instance injective_mapCplx_X (P : A ⥤ B) [P.Additive] [P.PreservesInjectiveObjects]
    {X : A} (I : InjectiveResolution X) (i : ℕ) : Injective ((mapCplx P I).X i) :=
  injective_mapHomologicalComplex_obj P I.cocomplex I.injective i

omit [Abelian D] in
/-! ### The data carried by the two recursions -/

section Steps

variable (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X)
  (J : InjectiveResolution (P.obj X)) (φ : J.cocomplex ⟶ mapCplx P I)

/-- Morphisms `r : Kʲ ⟶ Jʲ` for `j = i, i + 1` that commute with the differentials, and a homotopy
from `φ ≫ r` to the identity in degree `i + 1`. -/
structure JStep (i : ℕ) where
  /-- the retraction in degree `i` -/
  r₀ : (mapCplx P I).X i ⟶ J.cocomplex.X i
  /-- the retraction in degree `i + 1` -/
  r₁ : (mapCplx P I).X (i + 1) ⟶ J.cocomplex.X (i + 1)
  /-- the retraction is a morphism of complexes in degree `i` -/
  chain : (mapCplx P I).d i (i + 1) ≫ r₁ = r₀ ≫ J.cocomplex.d i (i + 1)
  /-- the homotopy in degree `i + 1` -/
  h₀ : J.cocomplex.X (i + 1) ⟶ J.cocomplex.X i
  /-- the homotopy in degree `i + 2` -/
  h₁ : J.cocomplex.X (i + 2) ⟶ J.cocomplex.X (i + 1)
  /-- `φ` followed by the retraction is the identity up to homotopy, in degree `i + 1` -/
  hom : φ.f (i + 1) ≫ r₁ =
    𝟙 _ + J.cocomplex.d (i + 1) (i + 2) ≫ h₁ + h₀ ≫ J.cocomplex.d i (i + 1)

/-- Morphisms `r : Kʲ ⟶ Jʲ` for `j = i + 1, i + 2` that commute with the differentials, and a
homotopy from `r ≫ φ` to the identity in degree `i + 1`. -/
structure KStep (i : ℕ) where
  /-- the retraction in degree `i + 1` -/
  r₀ : (mapCplx P I).X (i + 1) ⟶ J.cocomplex.X (i + 1)
  /-- the retraction in degree `i + 2` -/
  r₁ : (mapCplx P I).X (i + 2) ⟶ J.cocomplex.X (i + 2)
  /-- the retraction is a morphism of complexes in degree `i + 1` -/
  chain : (mapCplx P I).d (i + 1) (i + 2) ≫ r₁ = r₀ ≫ J.cocomplex.d (i + 1) (i + 2)
  /-- the homotopy in degree `i + 1` -/
  h₀ : (mapCplx P I).X (i + 1) ⟶ (mapCplx P I).X i
  /-- the homotopy in degree `i + 2` -/
  h₁ : (mapCplx P I).X (i + 2) ⟶ (mapCplx P I).X (i + 1)
  /-- the retraction followed by `φ` is the identity up to homotopy, in degree `i + 1` -/
  hom : r₀ ≫ φ.f (i + 1) =
    𝟙 _ + (mapCplx P I).d (i + 1) (i + 2) ≫ h₁ + h₀ ≫ (mapCplx P I).d i (i + 1)

end Steps

/-! ### The inductive steps

Neither step needs left exactness of `P`; the exactness they consume is supplied as an
argument.  The step on the side of `J` does not need `P` to preserve injective objects either,
because both morphisms it builds land in `J`. -/

section Succ

variable (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X)
  (J : InjectiveResolution (P.obj X)) (φ : J.cocomplex ⟶ mapCplx P I) (i : ℕ)

/-- If `x ≫ y = 𝟙 + d ≫ h₁ + h₀ ≫ d₀` and `d₀ ≫ d = 0`, then `x ≫ y ≫ d = d + d ≫ h₁ ≫ d`. -/
private theorem comp_comp_eq_add_of_hom {a b c e : B} (x : a ⟶ b) (y : b ⟶ a) (d : a ⟶ e)
    (h₁ : e ⟶ a) (h₀ : a ⟶ c) (d₀ : c ⟶ a) (hd : d₀ ≫ d = 0)
    (h : x ≫ y = 𝟙 a + d ≫ h₁ + h₀ ≫ d₀) : x ≫ y ≫ d = d + d ≫ h₁ ≫ d := by
  rw [← Category.assoc, h, Preadditive.add_comp, Preadditive.add_comp, Category.id_comp,
    Category.assoc, Category.assoc, hd, comp_zero, add_zero]

/-- If `d ≫ t = d + d ≫ h ≫ d`, then `d ≫ (t - 𝟙 - h ≫ d) = 0`. -/
private theorem comp_sub_sub_eq_zero {a b : B} (d : a ⟶ b) (t : b ⟶ b) (h : b ⟶ a)
    (ht : d ≫ t = d + d ≫ h ≫ d) : d ≫ (t - 𝟙 b - h ≫ d) = 0 := by
  rw [Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id, ht]
  abel

/-- The composite `Kⁱ ⟶ Kⁱ⁺¹ ⟶ Jⁱ⁺¹ ⟶ Jⁱ⁺²` is zero. -/
theorem d_comp_r₁_comp_d (s : JStep P I J φ i) :
    (mapCplx P I).d i (i + 1) ≫ s.r₁ ≫ J.cocomplex.d (i + 1) (i + 2) = 0 := by
  rw [← Category.assoc, s.chain, Category.assoc, J.cocomplex.d_comp_d, comp_zero]

/-- The morphism `r` in degree `i + 2`, given by a `JStep` in degree `i`. -/
def jNextR (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    (mapCplx P I).X (i + 2) ⟶ J.cocomplex.X (i + 2) :=
  (exact_sc_of_exactAt _ i hK).descToInjective (s.r₁ ≫ J.cocomplex.d (i + 1) (i + 2))
    (d_comp_r₁_comp_d P I J φ i s)

/-- The morphism `jNextR` commutes with the differentials. -/
@[reassoc]
theorem d_comp_jNextR (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    (mapCplx P I).d (i + 1) (i + 2) ≫ jNextR P I J φ i s hK =
      s.r₁ ≫ J.cocomplex.d (i + 1) (i + 2) :=
  (exact_sc_of_exactAt _ i hK).comp_descToInjective _ _

/-- The composite of the differential and `φ ≫ jNextR` is the differential up to the homotopy. -/
theorem d_comp_comparison_comp_jNextR (s : JStep P I J φ i)
    (hK : (mapCplx P I).ExactAt (i + 1)) :
    J.cocomplex.d (i + 1) (i + 2) ≫ φ.f (i + 2) ≫ jNextR P I J φ i s hK =
      J.cocomplex.d (i + 1) (i + 2) +
        J.cocomplex.d (i + 1) (i + 2) ≫ s.h₁ ≫ J.cocomplex.d (i + 1) (i + 2) := by
  rw [← HomologicalComplex.Hom.comm_assoc, d_comp_jNextR]
  exact comp_comp_eq_add_of_hom _ _ _ _ _ _ (J.cocomplex.d_comp_d _ _ _) s.hom

/-- The morphism `φ ≫ jNextR - 𝟙 - h₁ ≫ d` is zero on the boundaries. -/
theorem d_comp_jNextH_sub (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    J.cocomplex.d (i + 1) (i + 2) ≫ (φ.f (i + 2) ≫ jNextR P I J φ i s hK - 𝟙 _ -
        s.h₁ ≫ J.cocomplex.d (i + 1) (i + 2)) = 0 := by
  exact comp_sub_sub_eq_zero _ _ _ (d_comp_comparison_comp_jNextR P I J φ i s hK)

/-- The homotopy `Jⁱ⁺³ ⟶ Jⁱ⁺²`, given by a `JStep` in degree `i`. -/
def jNextH (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    J.cocomplex.X (i + 3) ⟶ J.cocomplex.X (i + 2) :=
  (J.exact_succ (i + 1)).descToInjective
    (φ.f (i + 2) ≫ jNextR P I J φ i s hK - 𝟙 _ - s.h₁ ≫ J.cocomplex.d (i + 1) (i + 2))
    (d_comp_jNextH_sub P I J φ i s hK)

/-- The definition of `jNextH`. -/
@[reassoc]
theorem d_comp_jNextH (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    J.cocomplex.d (i + 2) (i + 3) ≫ jNextH P I J φ i s hK =
      φ.f (i + 2) ≫ jNextR P I J φ i s hK - 𝟙 _ -
        s.h₁ ≫ J.cocomplex.d (i + 1) (i + 2) :=
  (J.exact_succ (i + 1)).comp_descToInjective _ _

/-- If `K` is exact in degree `i + 1`, then a `JStep` in degree `i` gives one in degree `i + 1`. -/
def jStepSucc (s : JStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 1)) :
    JStep P I J φ (i + 1) where
  r₀ := s.r₁
  r₁ := jNextR P I J φ i s hK
  chain := d_comp_jNextR P I J φ i s hK
  h₀ := s.h₁
  h₁ := jNextH P I J φ i s hK
  hom := by rw [d_comp_jNextH P I J φ i s hK]; abel

variable [P.PreservesInjectiveObjects]

omit [P.PreservesInjectiveObjects] in
/-- The composite `Kⁱ⁺¹ ⟶ Kⁱ⁺² ⟶ Jⁱ⁺² ⟶ Jⁱ⁺³` is zero. -/
theorem d_comp_kr₁_comp_d (s : KStep P I J φ i) :
    (mapCplx P I).d (i + 1) (i + 2) ≫ s.r₁ ≫ J.cocomplex.d (i + 2) (i + 3) = 0 := by
  rw [← Category.assoc, s.chain, Category.assoc, J.cocomplex.d_comp_d, comp_zero]

/-- The morphism `r` in degree `i + 3`, given by a `KStep` in degree `i`. -/
def kNextR (s : KStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 2)) :
    (mapCplx P I).X (i + 3) ⟶ J.cocomplex.X (i + 3) :=
  (exact_sc_of_exactAt _ (i + 1) hK).descToInjective (s.r₁ ≫ J.cocomplex.d (i + 2) (i + 3))
    (d_comp_kr₁_comp_d P I J φ i s)

omit [P.PreservesInjectiveObjects] in
/-- The morphism `kNextR` commutes with the differentials. -/
@[reassoc]
theorem d_comp_kNextR (s : KStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 2)) :
    (mapCplx P I).d (i + 2) (i + 3) ≫ kNextR P I J φ i s hK =
      s.r₁ ≫ J.cocomplex.d (i + 2) (i + 3) :=
  (exact_sc_of_exactAt _ (i + 1) hK).comp_descToInjective _ _

omit [P.PreservesInjectiveObjects] in
/-- The composite of the differential and `r ≫ φ` is the differential up to the homotopy. -/
theorem d_comp_kr₁_comp_comparison (s : KStep P I J φ i) :
    (mapCplx P I).d (i + 1) (i + 2) ≫ s.r₁ ≫ φ.f (i + 2) =
      (mapCplx P I).d (i + 1) (i + 2) +
        (mapCplx P I).d (i + 1) (i + 2) ≫ s.h₁ ≫ (mapCplx P I).d (i + 1) (i + 2) := by
  rw [← Category.assoc, s.chain, Category.assoc, ← HomologicalComplex.Hom.comm]
  exact comp_comp_eq_add_of_hom _ _ _ _ _ _ (HomologicalComplex.d_comp_d _ _ _ _) s.hom

omit [P.PreservesInjectiveObjects] in
/-- The morphism `r ≫ φ - 𝟙 - h₁ ≫ d` is zero on the boundaries. -/
theorem d_comp_kNextH_sub (s : KStep P I J φ i) :
    (mapCplx P I).d (i + 1) (i + 2) ≫ (s.r₁ ≫ φ.f (i + 2) - 𝟙 _ -
        s.h₁ ≫ (mapCplx P I).d (i + 1) (i + 2)) = 0 := by
  exact comp_sub_sub_eq_zero _ _ _ (d_comp_kr₁_comp_comparison P I J φ i s)

/-- The homotopy `Kⁱ⁺³ ⟶ Kⁱ⁺²`, given by a `KStep` in degree `i`. -/
def kNextH (s : KStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 2)) :
    (mapCplx P I).X (i + 3) ⟶ (mapCplx P I).X (i + 2) :=
  (exact_sc_of_exactAt _ (i + 1) hK).descToInjective
    (s.r₁ ≫ φ.f (i + 2) - 𝟙 _ - s.h₁ ≫ (mapCplx P I).d (i + 1) (i + 2))
    (d_comp_kNextH_sub P I J φ i s)

/-- The definition of `kNextH`. -/
@[reassoc]
theorem d_comp_kNextH (s : KStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 2)) :
    (mapCplx P I).d (i + 2) (i + 3) ≫ kNextH P I J φ i s hK =
      s.r₁ ≫ φ.f (i + 2) - 𝟙 _ - s.h₁ ≫ (mapCplx P I).d (i + 1) (i + 2) :=
  (exact_sc_of_exactAt _ (i + 1) hK).comp_descToInjective _ _

/-- If `K` is exact in degree `i + 2`, then a `KStep` in degree `i` gives one in degree `i + 1`. -/
def kStepSucc (s : KStep P I J φ i) (hK : (mapCplx P I).ExactAt (i + 2)) :
    KStep P I J φ (i + 1) where
  r₀ := s.r₁
  r₁ := kNextR P I J φ i s hK
  chain := d_comp_kNextR P I J φ i s hK
  h₀ := s.h₁
  h₁ := kNextH P I J φ i s hK
  hom := by rw [d_comp_kNextH P I J φ i s hK]; abel

end Succ

/-! ### The bottom of the two recursions -/

section Base

variable (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects]
  {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (P.obj X))
  (φ : J.cocomplex ⟶ mapCplx P I) (hφ : augOf J ≫ φ.f 0 = mapAug P I)

omit [P.PreservesInjectiveObjects] in
include hφ in
/-- A morphism `K¹ ⟶ K⁰` that is a homotopy from `r ≫ φ` to the identity in degree zero. -/
def homotopyKZero : (mapCplx P I).X 1 ⟶ (mapCplx P I).X 0 :=
  (exact_mapAug P I).descToInjective (retractionZero P I J ≫ φ.f 0 - 𝟙 _)
    (RightDerivedCoEdge.mapAug_comp_retractionZero_comp_comparison_sub P I J φ hφ)

/-- The morphism `retractionZero ≫ φ⁰` is the identity up to the homotopy. -/
@[reassoc]
theorem retractionZero_comp_comparison :
    retractionZero P I J ≫ φ.f 0 =
      𝟙 _ + (mapCplx P I).d 0 1 ≫ homotopyKZero P I J φ hφ := by
  rw [homotopyKZero, (exact_mapAug P I).comp_descToInjective]
  abel

omit [P.PreservesInjectiveObjects] in
/-- The morphism `φ⁰ ≫ retractionZero` is the identity up to the homotopy. -/
@[reassoc]
theorem comparison_comp_retractionZero :
    φ.f 0 ≫ retractionZero P I J = 𝟙 _ + J.cocomplex.d 0 1 ≫ homotopyZero P I J φ hφ := by
  rw [d_comp_homotopyZero]
  abel

omit [P.PreservesInjectiveObjects] in
/-- The `JStep` in degree zero. -/
def jStepZero : JStep P I J φ 0 where
  r₀ := retractionZero P I J
  r₁ := retractionOne P I J
  chain := d_comp_retractionOne P I J
  h₀ := homotopyZero P I J φ hφ
  h₁ := homotopyOne P I J φ hφ
  hom := comparison_comp_retractionOne P I J φ hφ

omit [P.PreservesInjectiveObjects] in
/-- The composite `K⁰ ⟶ K¹ ⟶ J¹ ⟶ J²` is zero. -/
theorem d_comp_retractionOne_comp_d :
    (mapCplx P I).d 0 1 ≫ retractionOne P I J ≫ J.cocomplex.d 1 2 = 0 := by
  rw [← Category.assoc, d_comp_retractionOne, Category.assoc, J.cocomplex.d_comp_d, comp_zero]

omit [P.PreservesInjectiveObjects] in
/-- The morphism `K² ⟶ J²` that is compatible with `retractionOne`, if `K` is exact in degree
one. -/
def retractionTwo (hK : (mapCplx P I).ExactAt 1) :
    (mapCplx P I).X 2 ⟶ J.cocomplex.X 2 :=
  (exact_sc_of_exactAt _ 0 hK).descToInjective (retractionOne P I J ≫ J.cocomplex.d 1 2)
    (d_comp_retractionOne_comp_d P I J)

omit [P.PreservesInjectiveObjects] in
/-- The morphisms `retractionOne` and `retractionTwo` commute with the differentials. -/
@[reassoc]
theorem d_comp_retractionTwo (hK : (mapCplx P I).ExactAt 1) :
    (mapCplx P I).d 1 2 ≫ retractionTwo P I J hK = retractionOne P I J ≫ J.cocomplex.d 1 2 :=
  (exact_sc_of_exactAt _ 0 hK).comp_descToInjective _ _

/-- The composite of the differential and `retractionOne ≫ φ¹` is the differential up to the
homotopy. -/
theorem d_comp_retractionOne_comp_comparison :
    (mapCplx P I).d 0 1 ≫ retractionOne P I J ≫ φ.f 1 =
      (mapCplx P I).d 0 1 +
        (mapCplx P I).d 0 1 ≫ homotopyKZero P I J φ hφ ≫ (mapCplx P I).d 0 1 := by
  rw [← Category.assoc, d_comp_retractionOne, Category.assoc, ← HomologicalComplex.Hom.comm,
    ← Category.assoc, retractionZero_comp_comparison P I J φ hφ, Preadditive.add_comp,
    Category.id_comp, Category.assoc]

/-- The morphism `retractionOne ≫ φ¹ - 𝟙 - homotopyKZero ≫ d` is zero on the boundaries. -/
theorem d_comp_homotopyKOne_sub :
    (mapCplx P I).d 0 1 ≫ (retractionOne P I J ≫ φ.f 1 - 𝟙 _ -
        homotopyKZero P I J φ hφ ≫ (mapCplx P I).d 0 1) = 0 := by
  exact comp_sub_sub_eq_zero _ _ _ (d_comp_retractionOne_comp_comparison P I J φ hφ)

/-- A morphism `K² ⟶ K¹` that is a homotopy from `r ≫ φ` to the identity in degree one. -/
def homotopyKOne (hK : (mapCplx P I).ExactAt 1) :
    (mapCplx P I).X 2 ⟶ (mapCplx P I).X 1 :=
  (exact_sc_of_exactAt _ 0 hK).descToInjective
    (retractionOne P I J ≫ φ.f 1 - 𝟙 _ - homotopyKZero P I J φ hφ ≫ (mapCplx P I).d 0 1)
    (d_comp_homotopyKOne_sub P I J φ hφ)

/-- The definition of `homotopyKOne`. -/
@[reassoc]
theorem d_comp_homotopyKOne (hK : (mapCplx P I).ExactAt 1) :
    (mapCplx P I).d 1 2 ≫ homotopyKOne P I J φ hφ hK =
      retractionOne P I J ≫ φ.f 1 - 𝟙 _ -
        homotopyKZero P I J φ hφ ≫ (mapCplx P I).d 0 1 :=
  (exact_sc_of_exactAt _ 0 hK).comp_descToInjective _ _

/-- The `KStep` in degree zero, if `K` is exact in degree one. -/
def kStepZero (hK : (mapCplx P I).ExactAt 1) : KStep P I J φ 0 where
  r₀ := retractionOne P I J
  r₁ := retractionTwo P I J hK
  chain := d_comp_retractionTwo P I J hK
  h₀ := homotopyKZero P I J φ hφ
  h₁ := homotopyKOne P I J φ hφ hK
  hom := by rw [d_comp_homotopyKOne P I J φ hφ hK]; abel

/-- The `JStep` in the degrees `i ≤ n`, if `K` is exact in the degrees `1, …, n`. -/
def jStep (n : ℕ) (hK : ∀ q, 1 ≤ q → q ≤ n → (mapCplx P I).ExactAt q) :
    ∀ i, i ≤ n → JStep P I J φ i
  | 0, _ => jStepZero P I J φ hφ
  | (i + 1), hi => jStepSucc P I J φ i (jStep n hK i (by lia)) (hK (i + 1) (by lia) hi)

/-- The `KStep` in the degrees `i < n`, if `K` is exact in the degrees `1, …, n`. -/
def kStep (n : ℕ) (hK : ∀ q, 1 ≤ q → q ≤ n → (mapCplx P I).ExactAt q) :
    ∀ i, i + 1 ≤ n → KStep P I J φ i
  | 0, hi => kStepZero P I J φ hφ (hK 1 le_rfl hi)
  | (i + 1), hi => kStepSucc P I J φ i (kStep n hK i (by lia)) (hK (i + 2) (by lia) hi)

end Base

/-! ### The two chases -/

section Chases

variable (P : A ⥤ B) [P.Additive] {X : A} (I : InjectiveResolution X)
  (J : InjectiveResolution (P.obj X)) (φ : J.cocomplex ⟶ mapCplx P I)
  (Q : B ⥤ D) [Q.Additive] (i : ℕ)

/-- If there is a `JStep` in degree `i`, then `Hⁱ⁺¹(Q(φ))` is a monomorphism. -/
theorem mono_homologyMap_succ (s : JStep P I J φ i) :
    Mono (HomologicalComplex.homologyMap
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (i + 1)) := by
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ i (i + 1) (i + 2)
    (by simp) (by simp)]
  intro T x₂ hx₂ y₁ hy₁
  refine ⟨T, 𝟙 T, inferInstance, y₁ ≫ Q.map s.r₀ - x₂ ≫ Q.map s.h₀, ?_⟩
  have hx : x₂ ≫ Q.map (J.cocomplex.d (i + 1) (i + 2)) = 0 := hx₂
  have hy : x₂ ≫ Q.map (φ.f (i + 1)) = y₁ ≫ Q.map ((mapCplx P I).d i (i + 1)) := hy₁
  have hd : ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).d i (i + 1) =
      Q.map (J.cocomplex.d i (i + 1)) := rfl
  rw [Category.id_comp, hd, Preadditive.sub_comp, Category.assoc, Category.assoc,
    ← Q.map_comp s.r₀ (J.cocomplex.d i (i + 1)), ← Q.map_comp s.h₀ (J.cocomplex.d i (i + 1)),
    ← s.chain, Q.map_comp ((mapCplx P I).d i (i + 1)) s.r₁, ← Category.assoc y₁, ← hy,
    Category.assoc, ← Q.map_comp (φ.f (i + 1)) s.r₁, s.hom, Q.map_add, Q.map_add, Q.map_id,
    Preadditive.comp_add, Preadditive.comp_add]
  simp [reassoc_of% hx]

/-- If there is a `KStep` in degree `i`, then `Hⁱ⁺¹(Q(φ))` is an epimorphism. -/
theorem epi_homologyMap_succ (s : KStep P I J φ i) :
    Epi (HomologicalComplex.homologyMap
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) (i + 1)) := by
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ i (i + 1) (i + 2)
    (by simp) (by simp)]
  intro T y₂ hy₂
  have hy : y₂ ≫ Q.map ((mapCplx P I).d (i + 1) (i + 2)) = 0 := hy₂
  refine ⟨T, 𝟙 T, inferInstance, y₂ ≫ Q.map s.r₀, ?_, -(y₂ ≫ Q.map s.h₀), ?_⟩
  · rw [Functor.mapHomologicalComplex_obj_d, Category.assoc, ← Q.map_comp, ← s.chain,
      Q.map_comp, ← Category.assoc, hy, zero_comp]
  · rw [Category.id_comp, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_map_f, Category.assoc, ← Q.map_comp s.r₀ (φ.f (i + 1)), s.hom,
      Preadditive.neg_comp, Category.assoc, ← Q.map_comp s.h₀ ((mapCplx P I).d i (i + 1)),
      Q.map_add, Q.map_add, Q.map_id, Preadditive.comp_add, Preadditive.comp_add]
    have hid : y₂ ≫ 𝟙 (Q.obj ((mapCplx P I).X (i + 1))) = y₂ := Category.comp_id y₂
    simp only [Q.map_comp, ← Category.assoc, hy, zero_comp, hid]
    abel

end Chases

/-! ### Invertibility of the induced map on homology -/

section Homology

variable (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects]
  {X : A} (I : InjectiveResolution X) (J : InjectiveResolution (P.obj X))
  (φ : J.cocomplex ⟶ mapCplx P I) (hφ : augOf J ≫ φ.f 0 = mapAug P I)
  (Q : B ⥤ D) [Q.Additive]

omit [P.PreservesInjectiveObjects] in
include hφ in
/-- The morphism `H⁰(Q(φ))` is a monomorphism. -/
private theorem mono_homologyMap_zero : Mono (HomologicalComplex.homologyMap
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0) := by
  have hdJ : ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex).d 0 0 = 0 :=
    HomologicalComplex.shape _ 0 0 (by simp)
  have hdK : ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj (mapCplx P I)).d 0 0 = 0 :=
    HomologicalComplex.shape _ 0 0 (by simp)
  rw [HomologicalComplex.mono_homologyMap_iff_up_to_refinements _ 0 0 1 (by simp) (by simp)]
  intro T x₂ hx₂ y₁ hy₁
  refine ⟨T, 𝟙 T, inferInstance, 0, ?_⟩
  have hx : x₂ ≫ Q.map (J.cocomplex.d 0 1) = 0 := hx₂
  have hy : x₂ ≫ Q.map (φ.f 0) = 0 := by
    rw [Functor.mapHomologicalComplex_map_f] at hy₁; rw [hy₁, hdK, comp_zero]
  have key : x₂ ≫ Q.map (φ.f 0 ≫ retractionZero P I J) = 0 := by
    rw [Q.map_comp, ← Category.assoc, hy, zero_comp]
  rw [comparison_comp_retractionZero P I J φ hφ, Q.map_add, Q.map_id, Q.map_comp,
    Preadditive.comp_add, ← Category.assoc, hx, zero_comp, add_zero] at key
  have hid : x₂ ≫ 𝟙 (Q.obj (J.cocomplex.X 0)) = x₂ := Category.comp_id x₂
  rw [hid] at key
  rw [Category.id_comp, hdJ, comp_zero, key]

include hφ in
/-- The morphism `H⁰(Q(φ))` is an epimorphism. -/
private theorem epi_homologyMap_zero : Epi (HomologicalComplex.homologyMap
    ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0) := by
  have hdK : ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj (mapCplx P I)).d 0 0 = 0 :=
    HomologicalComplex.shape _ 0 0 (by simp)
  rw [HomologicalComplex.epi_homologyMap_iff_up_to_refinements _ 0 0 1 (by simp) (by simp)]
  intro T y₂ hy₂
  have hy : y₂ ≫ Q.map ((mapCplx P I).d 0 1) = 0 := hy₂
  refine ⟨T, 𝟙 T, inferInstance, y₂ ≫ Q.map (retractionZero P I J), ?_, 0, ?_⟩
  · rw [Functor.mapHomologicalComplex_obj_d, Category.assoc, ← Q.map_comp,
      ← d_comp_retractionOne P I J, Q.map_comp, ← Category.assoc, hy, zero_comp]
  · rw [Category.id_comp, hdK, comp_zero, add_zero, Functor.mapHomologicalComplex_map_f,
      Category.assoc, ← Q.map_comp, retractionZero_comp_comparison P I J φ hφ, Q.map_add,
      Q.map_id, Q.map_comp, Preadditive.comp_add, ← Category.assoc, hy, zero_comp, add_zero]
    exact (Category.comp_id y₂).symm

include hφ in
/-- The morphism `H⁰(Q(φ))` is an isomorphism. -/
theorem isIso_homologyMap_zero :
    IsIso (HomologicalComplex.homologyMap
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) 0) := by
  have := mono_homologyMap_zero P I J φ hφ Q
  have := epi_homologyMap_zero P I J φ hφ Q
  exact isIso_of_mono_of_epi _

include hφ in
/-- If `K` is exact in the degrees `1, …, i`, then `Hⁱ(Q(φ))` is an isomorphism. -/
theorem isIso_homologyMap_of_exactAt (i : ℕ)
    (hK : ∀ q, 1 ≤ q → q ≤ i → (mapCplx P I).ExactAt q) :
    IsIso (HomologicalComplex.homologyMap
      ((Q.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) i) := by
  cases i with
  | zero => exact isIso_homologyMap_zero P I J φ hφ Q
  | succ i =>
    have hm := mono_homologyMap_succ P I J φ Q i (jStep P I J φ hφ (i + 1) hK i (by lia))
    have he := epi_homologyMap_succ P I J φ Q i (kStep P I J φ hφ (i + 1) hK i le_rfl)
    exact isIso_of_mono_of_epi _

end Homology

/-! ### The edge morphism -/

section Edge

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects]
  (Q : B ⥤ D) [Q.Additive]

omit [HasInjectiveResolutions B] [PreservesFiniteLimits P] [P.PreservesInjectiveObjects] in
/-- If `RqP(X) = 0`, then `P` of the chosen injective resolution of `X` is exact in degree `q`. -/
theorem exactAt_mapCplx_of_isZero {X : A} (q : ℕ)
    (h : IsZero ((P.rightDerived q).obj X)) :
    (mapCplx P (injectiveResolution X)).ExactAt q := by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact h.of_iso ((injectiveResolution X).isoRightDerivedObj P q).symm

/-- If `RqP(X) = 0` for `1 ≤ q ≤ i`, then the edge morphism `RⁱQ(P(X)) ⟶ Rⁱ(P ⋙ Q)(X)` is an
isomorphism. -/
theorem isIso_edge_app (X : A) (i : ℕ)
    (hX : ∀ q, 1 ≤ q → q ≤ i → IsZero ((P.rightDerived q).obj X)) :
    IsIso ((RightDerivedEdge.edge P Q i).app X) := by
  rw [RightDerivedEdge.edge_app_eq P Q i (injectiveResolution X)
    (injectiveResolution (P.obj X)) (RightDerivedEdge.resolutionComparison P X)
    (RightDerivedEdge.ι_f_zero_comp_resolutionComparison P X)]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso'
    (isIso_homologyMap_of_exactAt P (injectiveResolution X)
      (injectiveResolution (P.obj X)) (RightDerivedEdge.resolutionComparison P X)
      (RightDerivedEdge.ι_f_zero_comp_resolutionComparison P X) Q i
      (fun q hq hqi ↦ exactAt_mapCplx_of_isZero P q (hX q hq hqi))) (Iso.isIso_inv _))

/-- The isomorphism `RⁱQ(P(X)) ≅ Rⁱ(P ⋙ Q)(X)`, if `RqP(X) = 0` for `1 ≤ q ≤ i`. -/
def edgeAppIso (X : A) (i : ℕ)
    (hX : ∀ q, 1 ≤ q → q ≤ i → IsZero ((P.rightDerived q).obj X)) :
    (P ⋙ Q.rightDerived i).obj X ≅ ((P ⋙ Q).rightDerived i).obj X :=
  haveI := isIso_edge_app P Q X i hX
  asIso ((RightDerivedEdge.edge P Q i).app X)

/-- The morphism of `edgeAppIso` is the edge morphism. -/
@[simp]
theorem edgeAppIso_hom (X : A) (i : ℕ)
    (hX : ∀ q, 1 ≤ q → q ≤ i → IsZero ((P.rightDerived q).obj X)) :
    (edgeAppIso P Q X i hX).hom = (RightDerivedEdge.edge P Q i).app X :=
  rfl

end Edge

end DCAG.Cohomology.RightDerivedEdgeIso

end
