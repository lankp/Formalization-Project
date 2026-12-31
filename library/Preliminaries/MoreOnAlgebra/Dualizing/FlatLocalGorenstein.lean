/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/FlatLocalGorenstein.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.OverField
public import Preliminaries.MoreOnAlgebra.Dualizing.ResidueFieldShift
public import Preliminaries.MoreOnAlgebra.Homology.InjectiveDimension.Criteria
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.HomFlat

/-!
# Gorenstein rings under flat local homomorphisms

Let `A → B` be a flat local homomorphism of Noetherian local rings. Then `B` is Gorenstein if and
only if `A` and the closed fibre `B / 𝔪_A B` are.

If `A` is Gorenstein, then `RHom_B(B / 𝔪_A B, B)` is the closed fibre in one degree, by flat base
change of `Ext_A(k, A)`. So the closed fibre and `B` are Gorenstein at the same time. If `B` is
Gorenstein, then so is `A`, since `Ext` commutes with the faithfully flat base change.

## Main results

* `Dualizing.isGorensteinLocalRing_iff_of_flat`: the statement above
* `Dualizing.isGorensteinLocalRing_of_ringEquiv`: a local ring isomorphic to a Gorenstein one is
  Gorenstein

## References

* [Stacks Project, Tag 0BJL](https://stacks.math.columbia.edu/tag/0BJL)
-/

@[expose] public section

namespace Dualizing

open IsLocalRing
open CategoryTheory
open scoped TensorProduct

universe uA uB uW

attribute [local instance] HasDerivedCategory.standard

/-- The restriction of scalars and `RHom_A(B, -)` are adjoint for `Ext`. -/
private noncomputable def derivedExtAdjunctionEquiv {A : Type uA} {B : Type uB}
    [CommRing A] [CommRing B] (q : A →+* B)
    (X : DerivedCategory (ModuleCat.{max uA uB uW} B))
    (Y : DerivedCategory (ModuleCat.{max uA uB uW} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((ModuleCat.restrictScalars.{max uA uB uW} q).mapDerivedCategory.obj X) Y i ≃
      DerivedCategory.Ext X ((derivedHom.{uA, max uB uW, uB} q).obj Y) i :=
  letI := derivedHomCommShift.{uA, max uB uW, uB} q
  ((Classical.choice (restrictScalarsDerived_adj_derivedHom.{uA, max uB uW, uB} q)).homEquiv X
    (Y⟦i⟧)).trans
      (Iso.homCongr (Iso.refl X) (((derivedHom.{uA, max uB uW, uB} q).commShiftIso i).app Y))

/-- The groups `Ext^n(M, N)` do not change under a lift to a larger universe. -/
private noncomputable def derivedExtUliftEquiv {R : Type uA} [CommRing R]
    (M N : ModuleCat.{uA} R) (n : ℕ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj M)
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj N) n ≃
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj M))
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj N)) n := by
  let F := ModuleCat.uliftFunctor.{uB, uA} R
  let e := Equiv.ofBijective (F.mapExtAddHom M N n)
    (Functor.mapExt_bijective_of_preservesProjectiveObjects F M N n)
  exact (Abelian.Ext.homEquiv.symm).trans (e.trans Abelian.Ext.homEquiv)

/-- The groups `Ext^i(k, R)` vanish for large `i` if and only if they do so in a larger universe. -/
private lemma residueExtVanish_iff_ulift (R : Type uA) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] :
    (∃ b : ℤ, ∀ i : ℤ, b < i →
      Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj
          (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R))))
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj
          (ModuleCat.of R R)) i)) ↔
    (∃ b : ℤ, ∀ i : ℤ, b < i →
      Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj
            (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R)))))
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj (ModuleCat.of R R))) i)) := by
  have key : ∀ i : ℤ, 0 ≤ i →
      (Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj
          (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R))))
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj
          (ModuleCat.of R R)) i) ↔
      Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj
            (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R)))))
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj (ModuleCat.of R R))) i)) := by
    intro i hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    exact (derivedExtUliftEquiv (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R)))
      (ModuleCat.of R R) n).subsingleton_congr
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨max b 0, fun i hi ↦ (key i (by lia)).mp (hb i (by lia))⟩
  · rintro ⟨b, hb⟩
    exact ⟨max b 0, fun i hi ↦ (key i (by lia)).mpr (hb i (by lia))⟩

/-- A Noetherian local ring `R` is Gorenstein if and only if `Ext^i(k, R)` vanishes for large `i`,
with modules in a larger universe. -/
private theorem isGorensteinLocalRing_iff_residueField_ext_vanishing_ulift
    (R : Type uA) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    IsGorensteinLocalRing R ↔
      ∃ b : ℤ, ∀ i : ℤ, b < i →
        Subsingleton (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
            ((ModuleCat.uliftFunctor.{uB} R).obj
              (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R)))))
          ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} R) 0).obj
            ((ModuleCat.uliftFunctor.{uB} R).obj (ModuleCat.of R R))) i) :=
  (isGorensteinLocalRing_iff_residueField_ext_vanishing R).trans (residueExtVanish_iff_ulift R)

universe uR uS uM

/-- Let `R → S` be flat with `R` Noetherian and `M` finite. Then `S ⊗ Ext^i_R(M, N) ≅ Ext^i_S(S ⊗ M,
S ⊗ N)`. -/
private lemma flatExtBaseChangeLinearEquiv
    {R : Type uA} {S : Type uB} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] [IsNoetherianRing R]
    (M : Type uA) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Type uA) [AddCommGroup N] [Module R N] (i : ℕ) :
    Nonempty
      ((S ⊗[R] (Abelian.Ext
        (ModuleCat.of R (ULift.{max uA uB} M))
        (ModuleCat.of R (ULift.{max uA uB} N)) i)) ≃ₗ[S]
       Abelian.Ext
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] M)))
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] N))) i) := by
  classical
  let RM := ModuleCat.of R (ULift.{max uA uB} M)
  let RN := ModuleCat.of R (ULift.{max uA uB} N)
  let SM := ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] M))
  let SN := ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] N))
  have hBase := DCAG.PseudoCoherence.baseChange_ext_bijective_of_pseudoCoherent
    R S M N
  dsimp only at hBase
  obtain ⟨η, t, hη, ht, htuniq, hall⟩ := hBase
  obtain ⟨β, hcomm, hβuniq, hβsmul, hβzero, hβfin, hβpc, hβbij⟩ := hall i
  have hβ : Function.Bijective β := hβbij ‹IsNoetherianRing R› ‹Module.Finite R M›
  let f : (S ⊗[R] Abelian.Ext RM RN i) →+ (Abelian.Ext SM SN i) :=
    β.comp (TensorProduct.comm R S (Abelian.Ext RM RN i)).toAddMonoidHom
  let g : (S ⊗[R] Abelian.Ext RM RN i) →ₗ[S] (Abelian.Ext SM SN i) :=
    { __ := f
      map_smul' := by
        intro r z
        change f (r • z) = r • f z
        induction z using TensorProduct.inductionOn with
        | tmul s e =>
            simpa [f, TensorProduct.smul_tmul'] using hβsmul e s r
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  exact ⟨LinearEquiv.ofBijective g
    (hβ.comp (TensorProduct.comm R S (Abelian.Ext RM RN i)).bijective)⟩

/-- Let `A → B` be faithfully flat with `A` Noetherian and `M` finite. Then `Ext^i_A(M, N)` vanishes
if and only if `Ext^i_B(B ⊗ M, B ⊗ N)` does. -/
private lemma flatExtVanish_iff_of_faithfullyFlat
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [Algebra A B]
    [Module.FaithfullyFlat A B]
    (M : Type uA) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (N : Type uA) [AddCommGroup N] [Module A N] (i : ℕ) :
    Subsingleton (Abelian.Ext
      (ModuleCat.of B (ULift.{max uB uA} (B ⊗[A] M)))
      (ModuleCat.of B (ULift.{max uB uA} (B ⊗[A] N))) i) ↔
    Subsingleton (Abelian.Ext
      (ModuleCat.of A (ULift.{max uB uA} M))
      (ModuleCat.of A (ULift.{max uB uA} N)) i) := by
  obtain ⟨e⟩ := flatExtBaseChangeLinearEquiv (R := A) (S := B) M N i
  exact e.toEquiv.subsingleton_congr.symm.trans
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A B)

/-- An exact functor that preserves injective objects preserves finite injective dimension. -/
private theorem finiteInjectiveDimension_map
    {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] [F.PreservesInjectiveObjects]
    {K : DerivedCategory C}
    (hK : DCAG.InjectiveDimension.HasFiniteInjectiveDimension K) :
    DCAG.InjectiveDimension.HasFiniteInjectiveDimension (F.mapDerivedCategory.obj K) := by
  obtain ⟨a, b, I, hIa, hIb, hI, ⟨e⟩⟩ := hK
  let J : CochainComplex D ℤ := (F.mapHomologicalComplex (.up ℤ)).obj I
  have : J.IsStrictlyGE a := inferInstance
  have : J.IsStrictlyLE b := inferInstance
  refine ⟨a, b, J, inferInstance, inferInstance, ?_, ?_⟩
  · exact fun i ↦ F.injective_obj_of_injective (hI i)
  · exact ⟨F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app I⟩

/-- If `R` is Gorenstein, there is a `b` such that `Ext^i(M, R)` vanishes for all `M` and all
`i > b`. -/
private theorem highExt_vanish_of_isGorenstein
    {R : Type uA} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : IsGorensteinLocalRing R) :
    ∃ b : ℤ, ∀ (M : ModuleCat.{max uB uA} R) (i : ℤ), b < i →
      Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj M)
        ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
          ((ModuleCat.uliftFunctor.{uB} R).obj (ModuleCat.of R R))) i) := by
  let F := ModuleCat.uliftFunctor.{uB, uA} R
  obtain ⟨a, b, I, hIa, hIb, hI, ⟨e⟩⟩ :=
    finiteInjectiveDimension_map F hR.finiteInjectiveDimension
  have hK : DCAG.InjectiveDimension.HasInjectiveAmplitude
      ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
        (F.obj (ModuleCat.of R R))) a b :=
    ⟨I, hIa, hIb, hI, ⟨((F.mapDerivedCategorySingleFunctor 0).app _).symm ≪≫ e⟩⟩
  exact ⟨b, fun M i hi ↦
    (DCAG.InjectiveDimension.hasInjectiveAmplitude_iff_ext_vanishing_iff_quotient_vanishing
      _ a b).1.mp hK M i (Or.inr hi)⟩

/-- If `A → B` is faithfully flat and `B` is Gorenstein, then so is `A`. -/
private theorem isGorensteinLocalRing_of_faithfullyFlat
    {A : Type uA} {B : Type uB} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [Module.FaithfullyFlat A B]
    (hB : IsGorensteinLocalRing B) :
    IsGorensteinLocalRing A := by
  classical
  apply (isGorensteinLocalRing_iff_residueField_ext_vanishing_ulift.{uA,
    max uA uB} A).mpr
  obtain ⟨b, hb⟩ := highExt_vanish_of_isGorenstein.{uB, max uA uB} hB
  refine ⟨max b 0, fun i hi ↦ ?_⟩
  have hi0 : 0 ≤ i := by lia
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  let M := Shrink.{uA} (A ⧸ maximalIdeal A)
  let SM := ModuleCat.of B (ULift.{max uA uB} (B ⊗[A] M))
  let SN := ModuleCat.of B (ULift.{max uA uB} (B ⊗[A] A))
  let BN := (ModuleCat.uliftFunctor.{max uA uB} B).obj (ModuleCat.of B B)
  let e : SN ≅ BN :=
    ((ULift.moduleEquiv : SN ≃ₗ[B] (B ⊗[A] A)).trans
      ((TensorProduct.AlgebraTensorModule.rid A B B).trans ULift.moduleEquiv.symm)).toModuleIso
  have hBN := hb SM n (by lia)
  have hSN : Subsingleton (Abelian.Ext SM SN n) :=
    (Abelian.Ext.homEquiv.trans
      (Iso.homCongr (Iso.refl _)
        ((shiftFunctor _ (n : ℤ)).mapIso
          ((DerivedCategory.singleFunctor _ 0).mapIso e)))).injective.subsingleton
  have hA := (flatExtVanish_iff_of_faithfullyFlat (A := A) (B := B) M A n).mp hSN
  exact (Abelian.Ext.homEquiv.subsingleton_congr).mp hA

/-- The isomorphism `H^i(RHom_R(S, K)) ≅ Ext^i_R(S, K)`. -/
@[stacks 0A71 "cohomology as Ext, with the derived functor constructed: RHom(B, -) is
AnyModel.derivedHom, the total right derived functor of coextension of scalars. Both rings in one
universe, modules in max v u, arbitrary models of the two derived categories"]
private noncomputable def derivedHomHomologyLinearEquivExt
    {R S : Type uA} [CommRing R] [CommRing S] (q : R →+* S)
    (K : DerivedCategory (ModuleCat.{max uB uA} R)) (i : ℤ) :
    ((ModuleCat.restrictScalars q).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max uB uA} S) i).obj
        ((derivedHom.{uA, uB} q).obj K))) ≃ₗ[R]
      DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
          ((ModuleCat.restrictScalars q).obj (ModuleCat.of S (ULift.{uB} S)))) K i :=
  (derivedCoextendScalarsHomologyLinearEquivExt q
    (derivedHom.{uA, uB} q)
    ((coextendScalarsToDerivedCategory.{uA, uB} q).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso (ModuleCat.{max uB uA} R)
        (.up ℤ)))).linearEquiv K i

/-- The groups `Ext^i` of two objects vanish for `i < 0`. -/
private lemma negative_ext_subsingleton
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (M N : C) (i : ℤ) (hi : i < 0) :
    Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor C 0).obj M)
      ((DerivedCategory.singleFunctor C 0).obj N) i) := by
  let e := ((DerivedCategory.singleFunctors C).shiftIso i (-i) 0 (by lia)).app N
  refine subsingleton_of_forall_eq 0 (fun f ↦ ?_)
  apply (cancel_mono e.hom).mp
  rw [Limits.zero_comp]
  exact DerivedCategory.TStructure.t.zero (f ≫ e.hom) 0 (-i) (by lia)

/-- If `R` is Gorenstein with residue field `k`, then `Ext^i(k, R)` is `k` in one degree and zero in
the others. -/
private theorem residueField_ext_one_degree
    (R : Type uA) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (hR : IsGorensteinLocalRing R) :
    let k := ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R))
    let kR := (ModuleCat.restrictScalars (residue R)).obj k
    let K := (DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj (ModuleCat.of R R)
    ∃ d : ℤ,
      Nonempty ((DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj kR) K d) ≃ₗ[R] kR) ∧
      ∀ i : ℤ, i ≠ d → Subsingleton (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj kR) K i) := by
  classical
  dsimp only
  let k := ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R))
  let K := (DerivedCategory.singleFunctor (ModuleCat.{uA} R) 0).obj (ModuleCat.of R R)
  let D := (derivedHom.{uA, 0} (residue R)).obj K
  let S := (DerivedCategory.singleFunctor (ModuleCat.{uA} (ResidueField R)) 0).obj k
  let H := DerivedCategory.homologyFunctor (ModuleCat.{uA} (ResidueField R))
  let F := ModuleCat.restrictScalars.{uA} (residue R)
  obtain ⟨n, ⟨e⟩⟩ := derivedHom_localResidueField_iso_shift.{uA, 0} K hR
  let eH : (H (-n)).obj D ≅ k :=
    (H (-n)).mapIso e ≪≫ ((H 0).shiftIso n (-n) 0 (add_neg_cancel n)).app S ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app k
  refine ⟨-n, ⟨(derivedHomHomologyLinearEquivExt.{uA, 0} (residue R) K (-n)).symm.trans
    (F.mapIso eH).toLinearEquiv⟩, ?_⟩
  intro i hi
  let eHi : (H i).obj D ≅ (H (n + i)).obj S :=
    (H i).mapIso e ≪≫ ((H 0).shiftIso n i (n + i) rfl).app S
  have hz : Limits.IsZero ((H (n + i)).obj S) := by
    rcases lt_or_gt_of_ne (show n + i ≠ 0 by lia) with h | h
    · exact S.isZero_of_isGE 0 _ h
    · exact S.isZero_of_isLE 0 _ h
  exact (((derivedHomHomologyLinearEquivExt.{uA, 0} (residue R) K i).toEquiv).subsingleton_congr).mp
      (ModuleCat.isZero_iff_subsingleton.mp (F.map_isZero (hz.of_iso eHi)))

/-- The base change of the residue field is the closed fibre. -/
private noncomputable def residueFieldBaseChangeLinearEquiv
    (R : Type uA) (S : Type uB) [CommRing R] [CommRing S]
    [IsLocalRing R] [Algebra R S] :
    (S ⊗[R] ((ModuleCat.restrictScalars (residue R)).obj
      (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R))))) ≃ₗ[S]
      (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (ULift.moduleEquiv : ((ModuleCat.restrictScalars (residue R)).obj
      (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R)))) ≃ₗ[R]
        (ResidueField R))).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (maximalIdeal R)).symm.toLinearEquiv

/-- Let `R → S` be flat and `R` Gorenstein with residue field `k`. Then `Ext^n_S(S ⊗ k, S)` is the
closed fibre in one degree and zero in the others. -/
private theorem residueField_ext_baseChange_one_degree
    (R : Type uA) (S : Type uB) [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra R S] [Module.Flat R S]
    (hR : IsGorensteinLocalRing R) :
    let k := (ModuleCat.restrictScalars (residue R)).obj
      (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R)))
    ∃ d : ℤ, 0 ≤ d ∧ ∀ n : ℕ,
      let E := Abelian.Ext
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] k)))
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] R))) n
      (↑n = d → Nonempty (E ≃ₗ[S]
        (S ⧸ (maximalIdeal R).map (algebraMap R S)))) ∧
      (↑n ≠ d → Subsingleton E) := by
  let k := (ModuleCat.restrictScalars (residue R)).obj
    (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R)))
  have hk : Module.Finite R k := inferInstanceAs (Module.Finite R (ULift.{0} (ResidueField R)))
  let F := ModuleCat.uliftFunctor.{max uA uB, uA} R
  obtain ⟨d, ⟨ed⟩, hd⟩ := residueField_ext_one_degree R hR
  have hd0 : 0 ≤ d := by
    by_contra h
    have hz := negative_ext_subsingleton k (ModuleCat.of R R) d (by lia)
    have hz' : Subsingleton k := ed.symm.injective.subsingleton
    exact (zero_ne_one : (0 : ResidueField R) ≠ 1)
      (congrArg ULift.down (hz'.elim (ULift.up 0) (ULift.up 1)))
  refine ⟨d, hd0, fun n ↦ ?_⟩
  let eLift := (LinearEquiv.ofBijective
    (F.mapExtLinearMap R k (ModuleCat.of R R) n)
    (Functor.mapExt_bijective_of_preservesProjectiveObjects F k (ModuleCat.of R R) n)).symm
  let e := eLift.trans (Abelian.Ext.homLinearEquiv (R := R))
  obtain ⟨eBase⟩ := flatExtBaseChangeLinearEquiv (R := R) (S := S) k R n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · subst hn
    exact ⟨eBase.symm.trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) (e.trans ed)).trans
        (residueFieldBaseChangeLinearEquiv R S))⟩
  · have := hd n hn
    have := e.injective.subsingleton
    exact eBase.toEquiv.subsingleton_congr.1 (inferInstanceAs
      (Subsingleton (S ⊗[R] Abelian.Ext (F.obj k) (F.obj (ModuleCat.of R R)) n)))

/-- An `R`-linear isomorphism of `R / I`-modules is `R / I`-linear. -/
private noncomputable def quotientModuleIsoOfRestrictScalars
    {R : Type uA} [CommRing R] (I : Ideal R)
    (M N : ModuleCat.{max uB uA} (R ⧸ I))
    (e : ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M) ≃ₗ[R]
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj N)) : M ≅ N := by
  let f : M ≃ₗ[R ⧸ I] N :=
    { __ := e.toAddEquiv
      map_smul' := by
        intro a m
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact e.map_smul r m }
  exact f.toModuleIso

/-- The groups `Ext^n_S` from the closed fibre and from `S ⊗ k` to `S` agree. -/
private noncomputable def closedFibreExtLinearEquiv
    (R : Type uA) (S : Type uB) [CommRing R] [CommRing S]
    [IsLocalRing R] [Algebra R S] (n : ℕ) :
    let F := S ⧸ (maximalIdeal R).map (algebraMap R S)
    let q := Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))
    let k := (ModuleCat.restrictScalars (residue R)).obj
      (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R)))
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} S) 0).obj
        ((ModuleCat.restrictScalars q).obj (ModuleCat.of F (ULift.{max uA uB} F))))
      ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} S) 0).obj
        (ModuleCat.of S (ULift.{max uA uB} S))) n ≃ₗ[S]
      Abelian.Ext
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] k)))
        (ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] R))) n := by
  dsimp only
  let F := S ⧸ (maximalIdeal R).map (algebraMap R S)
  let q := Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))
  let k := (ModuleCat.restrictScalars (residue R)).obj
    (ModuleCat.of (ResidueField R) (ULift.{0} (ResidueField R)))
  let eM : ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] k)) ≅
      (ModuleCat.restrictScalars q).obj (ModuleCat.of F (ULift.{max uA uB} F)) :=
    ((ULift.moduleEquiv : ULift.{max uA uB} (S ⊗[R] k) ≃ₗ[S] (S ⊗[R] k)).trans
      ((residueFieldBaseChangeLinearEquiv R S).trans ULift.moduleEquiv.symm)).toModuleIso
  let eN : ModuleCat.of S (ULift.{max uA uB} (S ⊗[R] R)) ≅
      ModuleCat.of S (ULift.{max uA uB} S) :=
    ((ULift.moduleEquiv : ULift.{max uA uB} (S ⊗[R] R) ≃ₗ[S] (S ⊗[R] R)).trans
      ((TensorProduct.AlgebraTensorModule.rid R S S).trans ULift.moduleEquiv.symm)).toModuleIso
  exact (Linear.homCongr S
    ((DerivedCategory.singleFunctor _ 0).mapIso eM.symm)
    ((shiftFunctor _ (n : ℤ)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso eN.symm))).trans
      Abelian.Ext.homLinearEquiv.symm

/-- An object of the derived category whose cohomology is an object `M` in one degree is `M` in this
degree. -/
private theorem nonempty_iso_single_of_homology {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {X : DerivedCategory C} {d : ℤ} {M : C}
    (hX : ∀ i ≠ d, Limits.IsZero ((DerivedCategory.homologyFunctor C i).obj X))
    (e : (DerivedCategory.homologyFunctor C d).obj X ≅ M) :
    Nonempty (X ≅ (DerivedCategory.singleFunctor C d).obj M) := by
  have : X.IsGE d := (DerivedCategory.isGE_iff X d).2 fun i hi ↦ hX i (by lia)
  have : X.IsLE d := (DerivedCategory.isLE_iff X d).2 fun i hi ↦ hX i (by lia)
  obtain ⟨W, ⟨eW⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X d
  let eWM : W ≅ M := ((DerivedCategory.homologyFunctor C d).mapIso eW ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ d).app W).symm ≪≫ e
  exact ⟨eW ≪≫ (DerivedCategory.singleFunctor _ d).mapIso eWM⟩

/-- Let `R → S` be flat, `R` Gorenstein and `F` the closed fibre. Then `RHom_S(F, S)` is `F` in one
degree. -/
private theorem derivedHom_closedFibre_iso_single
    (R : Type uA) (S : Type uB) [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsLocalRing R] [Algebra R S] [Module.Flat R S]
    (hR : IsGorensteinLocalRing R) :
    let F := S ⧸ (maximalIdeal R).map (algebraMap R S)
    let q := Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))
    ∃ d : ℤ, Nonempty
      ((derivedHom.{uB, max uA uB} q).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max uA uB} S) 0).obj
          (ModuleCat.of S (ULift.{max uA uB} S))) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{max uA uB} F) d).obj
          (ModuleCat.of F (ULift.{max uA uB} F))) := by
  dsimp only
  let I := (maximalIdeal R).map (algebraMap R S)
  let F := S ⧸ I
  let q := Ideal.Quotient.mk I
  let T := ModuleCat.restrictScalars.{max uA uB} q
  let K := (DerivedCategory.singleFunctor (ModuleCat.{max uA uB} S) 0).obj
    (ModuleCat.of S (ULift.{max uA uB} S))
  let U := ModuleCat.of F (ULift.{max uA uB} F)
  obtain ⟨d, hd0, hd⟩ := residueField_ext_baseChange_one_degree R S hR
  let c (i : ℤ) := derivedHomHomologyLinearEquivExt.{uB, max uA uB} q K i
  refine ⟨d, ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd0
  obtain ⟨e⟩ := (hd n).1 rfl
  refine nonempty_iso_single_of_homology (fun i hi ↦ ModuleCat.isZero_iff_subsingleton.2 ?_)
    (quotientModuleIsoOfRestrictScalars I _ U (((c n).trans (closedFibreExtLinearEquiv R S n)).trans
      (e.trans ULift.moduleEquiv.symm)))
  obtain hi0 | hi0 := lt_or_ge i 0
  · have := negative_ext_subsingleton (T.obj U) (ModuleCat.of S (ULift.{max uA uB} S)) i hi0
    exact (c i).injective.subsingleton
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have := (hd m).2 hi
    exact ((c m).trans (closedFibreExtLinearEquiv R S m)).injective.subsingleton

/-- Let `RHom_R(R / I, R) ≅ (R / I)[-d]`. Then `Ext^i_R(M, R) ≅ Ext^{i - d}_{R / I}(M, R / I)` for
every `R / I`-module `M`. -/
private noncomputable def closedFibreDerivedExtEquiv
    {R : Type uA} [CommRing R] (I : Ideal R) (d : ℤ)
    (e : (derivedHom.{uA, uB} (Ideal.Quotient.mk I)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
          (ModuleCat.of R (ULift.{uB} R))) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) d).obj
          (ModuleCat.of (R ⧸ I) (ULift.{uB} (R ⧸ I))))
    (M : ModuleCat.{max uB uA} (R ⧸ I)) (i : ℤ) :
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj M))
      ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
        (ModuleCat.of R (ULift.{uB} R))) i ≃
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) 0).obj M)
      ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) 0).obj
        (ModuleCat.of (R ⧸ I) (ULift.{uB} (R ⧸ I)))) (i - d) := by
  let q := Ideal.Quotient.mk I
  let T := ModuleCat.restrictScalars.{max uB uA} q
  let K := (DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
    (ModuleCat.of R (ULift.{uB} R))
  let U := ModuleCat.of (R ⧸ I) (ULift.{uB} (R ⧸ I))
  let X := (DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) 0).obj M
  let Y := (DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) 0).obj U
  let eD : (derivedHom.{uA, uB} q).obj K ≅ Y⟦-d⟧ :=
    e ≪≫ (((DerivedCategory.singleFunctors (ModuleCat.{max uB uA} (R ⧸ I))).shiftIso
      (-d) d 0 (by lia)).app U).symm
  let eShift := (shiftFunctor _ i).mapIso eD ≪≫
    ((shiftFunctorAdd' _ (-d) i (i - d) (by lia)).app Y).symm
  exact (Iso.homCongr ((T.mapDerivedCategorySingleFunctor 0).app M).symm (Iso.refl _)).trans
    ((derivedExtAdjunctionEquiv.{uA, uA, uB} q X K i).trans
      (Iso.homCongr (Iso.refl X) eShift))

private theorem isGorensteinLocalRing_iff_quotient_of_derivedHom_iso_single
    {R : Type uA} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (d : ℤ)
    (e : (derivedHom.{uA, uB} (Ideal.Quotient.mk I)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max uB uA} R) 0).obj
          (ModuleCat.of R (ULift.{uB} R))) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{max uB uA} (R ⧸ I)) d).obj
          (ModuleCat.of (R ⧸ I) (ULift.{uB} (R ⧸ I)))) :
    IsGorensteinLocalRing R ↔ IsGorensteinLocalRing (R ⧸ I) := by
  let F := R ⧸ I
  let T := ModuleCat.restrictScalars.{max uB uA} (Ideal.Quotient.mk I)
  constructor
  · intro hR
    apply (isGorensteinLocalRing_iff_residueField_ext_vanishing_ulift.{uA, uB} F).2
    obtain ⟨b, hb⟩ := highExt_vanish_of_isGorenstein.{uA, uB} hR
    refine ⟨b - d, fun i hi ↦ ?_⟩
    have hz := (closedFibreDerivedExtEquiv I d e _ (i + d)).subsingleton_congr.1
      (hb (T.obj ((ModuleCat.uliftFunctor.{uB} F).obj
        (ModuleCat.of F (Shrink.{uA} (F ⧸ maximalIdeal F))))) (i + d) (by lia))
    rw [add_sub_cancel_right] at hz
    exact hz
  · intro hF
    apply (isGorensteinLocalRing_iff_residueField_ext_vanishing_ulift.{uA, uB} R).2
    obtain ⟨b, hb⟩ := highExt_vanish_of_isGorenstein.{uA, uB} hF
    have hI : I ≤ maximalIdeal R := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.1 inferInstance)
    let g : F →+* ResidueField R := Ideal.Quotient.lift I (residue R)
      (fun x hx ↦ (residue_eq_zero_iff x).2 (hI hx))
    let M : ModuleCat.{max uB uA} F := (ModuleCat.restrictScalars g).obj
      (ModuleCat.of (ResidueField R) (ULift.{uB} (ResidueField R)))
    let kR := (ModuleCat.uliftFunctor.{uB} R).obj
      (ModuleCat.of R (Shrink.{uA} (R ⧸ maximalIdeal R)))
    let ek : kR ≅ T.obj M :=
      ((ULift.moduleEquiv : kR ≃ₗ[R] Shrink.{uA} (R ⧸ maximalIdeal R)).trans
        ((Shrink.linearEquiv R (R ⧸ maximalIdeal R)).trans ULift.moduleEquiv.symm)).toModuleIso
    exact ⟨b + d, fun i hi ↦ ((Iso.homCongr ((DerivedCategory.singleFunctor _ 0).mapIso ek)
      (Iso.refl _)).trans (closedFibreDerivedExtEquiv I d e M i)).subsingleton_congr.2
        (hb M (i - d) (by lia))⟩

universe u v

/-- Let `A → B` be a flat local homomorphism of Noetherian local rings. Then `B` is Gorenstein if
and only if `A` and the closed fibre are. -/
@[stacks 0BJL]
theorem isGorensteinLocalRing_iff_of_flat
    (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    let I := (maximalIdeal A).map (algebraMap A B)
    let _ : Nontrivial (B ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr
        (IsLocalRing.map_maximalIdeal_lt_top (algebraMap A B)).ne
    let _ : IsLocalHom (Ideal.Quotient.mk I) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    let _ : IsLocalRing (B ⧸ I) :=
      IsLocalRing.of_surjective _ Ideal.Quotient.mk_surjective
    IsGorensteinLocalRing B ↔
      (IsGorensteinLocalRing A ∧
        IsGorensteinLocalRing (B ⧸ I)) := by
  intro I hnontrivial hlocalhom hlocal
  have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
  suffices hfibre : IsGorensteinLocalRing A →
      (IsGorensteinLocalRing B ↔
        IsGorensteinLocalRing
          (B ⧸ (maximalIdeal A).map (algebraMap A B))) by
    refine ⟨fun hB ↦ ?_, fun ⟨hA, hF⟩ ↦ (hfibre hA).mpr hF⟩
    have hA := isGorensteinLocalRing_of_faithfullyFlat (A := A) hB
    exact ⟨hA, (hfibre hA).mp hB⟩
  intro hA
  obtain ⟨d, ⟨e⟩⟩ := derivedHom_closedFibre_iso_single A B hA
  exact isGorensteinLocalRing_iff_quotient_of_derivedHom_iso_single I d e

/-- A Noetherian local ring that is isomorphic to a Gorenstein local ring, possibly in another
universe, is Gorenstein. -/
theorem isGorensteinLocalRing_of_ringEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsNoetherianRing R] [IsNoetherianRing S] [IsLocalRing R] [IsLocalRing S]
    (e : R ≃+* S) (hS : IsGorensteinLocalRing S) : IsGorensteinLocalRing R := by
  let := e.toRingHom.toAlgebra
  let : IsLocalHom (algebraMap R S) :=
    IsLocalHom.of_surjective _ e.surjective
  let : Module.Flat R S := RingHom.Flat.of_bijective e.bijective
  exact ((isGorensteinLocalRing_iff_of_flat R S).mp hS).1

end Dualizing
