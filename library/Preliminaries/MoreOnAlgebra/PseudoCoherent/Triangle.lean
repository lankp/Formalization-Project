/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Triangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Preliminaries.Tags.EgaSgaAttribute
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import Preliminaries.MoreOnAlgebra.HomologicalFunctorFiveLemma
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent

/-!
# Pseudo-coherence in distinguished triangles

Let `(K, L, M)` be a distinguished triangle in `D(R)`.  Pseudo-coherence of two of the objects, in
suitable degrees, gives that of the third.

## References

* [Stacks Project, Tag 064R](https://stacks.math.columbia.edu/tag/064R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u v

variable {R : Type u} [Ring R]

/-! ### Stupid truncations -/
namespace truncGEaux

/-- The brutal (stupid) truncation `σ_{≥n}P`. See also [EGA, 0 11.5.1], [SGA, 4 XVII 1.1.16].
It is reducible: its terms are identified with those of `P` through those of the extension. -/
noncomputable abbrev Ptrunc (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{v} R) ℤ :=
  (P.restriction (ComplexShape.embeddingUpIntGE n)).extend (ComplexShape.embeddingUpIntGE n)

/-- For `n ≤ i`, the embedding `embeddingUpIntGE n` sends `(i - n).toNat` to `i`. -/
lemma emb_f_eq (n i : ℤ) (h : n ≤ i) :
    (ComplexShape.embeddingUpIntGE n).f (i - n).toNat = i := by
  rw [ComplexShape.embeddingUpIntGE_f]; lia

/-- Degreewise component of the inclusion `σ_{≥n}P ↪ P`. -/
noncomputable def ιcomp (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    (Ptrunc n P).X i ⟶ P.X i :=
  if h : n ≤ i then
    (HomologicalComplex.extendXIso (P.restriction (ComplexShape.embeddingUpIntGE n))
      (ComplexShape.embeddingUpIntGE n) (emb_f_eq n i h)).hom ≫
    (HomologicalComplex.restrictionXIso P (ComplexShape.embeddingUpIntGE n) (emb_f_eq n i h)).hom
  else 0

/-- Below degree `n`, the truncation `σ_{≥n}P` has zero terms. -/
private lemma isZero_Ptrunc_X (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)
    (hi : i < n) : Limits.IsZero ((Ptrunc n P).X i) := by
  apply HomologicalComplex.isZero_extend_X
  intro k; rw [ComplexShape.embeddingUpIntGE_f]; lia

/-- The components `ιcomp n P` commute with the differentials of `σ_{≥n}P` and `P`. -/
lemma ιcomp_comm (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) :
    ιcomp n P i ≫ P.d i (i+1) = (Ptrunc n P).d i (i+1) ≫ ιcomp n P (i+1) := by
  by_cases hi : n ≤ i
  · have hi1 : n ≤ i + 1 := by lia
    rw [ιcomp, ιcomp, dite_eq_left hi, dite_eq_left hi1]
    change _ = ((P.restriction (ComplexShape.embeddingUpIntGE n)).extend
        (ComplexShape.embeddingUpIntGE n)).d i (i+1) ≫ _
    rw [HomologicalComplex.extend_d_eq _ (ComplexShape.embeddingUpIntGE n)
          (emb_f_eq n i hi) (emb_f_eq n (i+1) hi1),
        HomologicalComplex.restriction_d_eq _ (ComplexShape.embeddingUpIntGE n)
          (emb_f_eq n i hi) (emb_f_eq n (i+1) hi1)]
    simp
  · have : ιcomp n P i = 0 := by rw [ιcomp]; simp [hi]
    rw [this]
    rw [Limits.IsZero.eq_zero_of_src (isZero_Ptrunc_X n P i (by lia))
      ((Ptrunc n P).d i (i+1) ≫ ιcomp n P (i+1))]; simp

/-- The inclusion chain map `σ_{≥n}P ⟶ P`. See also [EGA, 0 11.5.1]. -/
noncomputable def ιmap (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) : Ptrunc n P ⟶ P where
  f i := ιcomp n P i
  comm' i j hij := by obtain rfl : i + 1 = j := hij; exact ιcomp_comm n P i

/-- For `n ≤ i`, the degree-`i` component of the inclusion `σ_{≥n}P ↪ P` is an isomorphism. -/
lemma ιcomp_isIso (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (hi : n ≤ i) :
    IsIso (ιcomp n P i) := by
  rw [ιcomp, dite_eq_left hi]
  exact IsIso.comp_isIso' inferInstance inferInstance

/-- For `n ≤ i`, the truncation agrees with `P` in degree `i`. See also [EGA, 0 11.5.1],
[SGA, 4 XVII 1.1.16]. -/
noncomputable def PtruncXIso (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (hi : n ≤ i) :
    (Ptrunc n P).X i ≅ P.X i :=
  (HomologicalComplex.extendXIso (P.restriction (ComplexShape.embeddingUpIntGE n))
    (ComplexShape.embeddingUpIntGE n) (emb_f_eq n i hi)) ≪≫
  (HomologicalComplex.restrictionXIso P (ComplexShape.embeddingUpIntGE n) (emb_f_eq n i hi))

/-- The truncation `σ_{≥n}P` is strictly concentrated in degrees `≥ n`. See also
[SGA, 4 XVII 1.1.16]. -/
instance Ptrunc_strictlyGE (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) :
    (Ptrunc n P).IsStrictlyGE n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply HomologicalComplex.isZero_extend_X
  intro k; rw [ComplexShape.embeddingUpIntGE_f]; lia

/-- If `P` is strictly concentrated in degrees `≤ b`, then so is `σ_{≥n}P`. -/
instance Ptrunc_strictlyLE (n b : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) [P.IsStrictlyLE b] :
    (Ptrunc n P).IsStrictlyLE b := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  by_cases hni : n ≤ i
  · exact (PtruncXIso n P i hni).isZero_iff.mpr (CochainComplex.isZero_of_isStrictlyLE P b i hi)
  · apply HomologicalComplex.isZero_extend_X
    intro k; rw [ComplexShape.embeddingUpIntGE_f]; lia

/-- If every term of `P` is finite free, then so is every term of `σ_{≥n}P`. -/
lemma Ptrunc_finiteFree (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ)
    (hP : ∀ i, Module.Finite R (P.X i) ∧ Module.Free R (P.X i)) (i : ℤ) :
    Module.Finite R ((Ptrunc n P).X i) ∧ Module.Free R ((Ptrunc n P).X i) := by
  by_cases hi : n ≤ i
  · obtain ⟨hfin, hfree⟩ := hP i
    have el : (Ptrunc n P).X i ≃ₗ[R] (P.X i) := (PtruncXIso n P i hi).toLinearEquiv
    exact ⟨Module.Finite.equiv el.symm, Module.Free.of_equiv el.symm⟩
  · have hsub : Subsingleton ((Ptrunc n P).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_Ptrunc_X n P i (by lia))
    exact ⟨Module.Finite.of_finite, Module.Free.of_subsingleton R _⟩

/-- For `i > n`, the truncation inclusion is a quasi-isomorphism in degree `i`. -/
lemma isIso_homologyMap_ι (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (hi : n < i) :
    IsIso (HomologicalComplex.homologyMap (ιmap n P) i) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff]
  have h1 : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) i).map (ιmap n P)).τ₁ := by
    rw [HomologicalComplex.shortComplexFunctor_map_τ₁]
    change IsIso (ιcomp n P _)
    have he : (ComplexShape.up ℤ).prev i = i - 1 := by
      rw [ComplexShape.prev_eq' _ (show (ComplexShape.up ℤ).Rel (i-1) i by simp)]
    rw [he]; exact ιcomp_isIso n P (i-1) (by lia)
  have h2 : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) i).map (ιmap n P)).τ₂ := by
    rw [HomologicalComplex.shortComplexFunctor_map_τ₂]
    exact ιcomp_isIso n P i (by lia)
  have h3 : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) i).map (ιmap n P)).τ₃ := by
    rw [HomologicalComplex.shortComplexFunctor_map_τ₃]
    change IsIso (ιcomp n P _)
    have he : (ComplexShape.up ℤ).next i = i + 1 := by
      rw [ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel i (i+1) by simp)]
    rw [he]; exact ιcomp_isIso n P (i+1) (by lia)
  have : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) i).map (ιmap n P)) := ShortComplex.isIso_of_isIso _
  exact ShortComplex.quasiIso_of_isIso _

/-- At degree `n`, the truncation inclusion is epi on homology. -/
lemma epi_homologyMap_ι (n : ℤ) (P : CochainComplex (ModuleCat.{v} R) ℤ) :
    Epi (HomologicalComplex.homologyMap (ιmap n P) n) := by
  change Epi (ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) n).map (ιmap n P)))
  have h2 : IsIso ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) n).map (ιmap n P)).τ₂ := by
    rw [HomologicalComplex.shortComplexFunctor_map_τ₂]
    exact ιcomp_isIso n P n (by lia)
  have h3 : Mono ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) n).map (ιmap n P)).τ₃ := by
    rw [HomologicalComplex.shortComplexFunctor_map_τ₃]
    change Mono (ιcomp n P _)
    have he : (ComplexShape.up ℤ).next n = n + 1 := by
      rw [ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel n (n+1) by simp)]
    rw [he]
    have := ιcomp_isIso n P (n+1) (by lia)
    infer_instance
  have : IsIso (ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R)
      (ComplexShape.up ℤ) n).map (ιmap n P))) := ShortComplex.isIso_cyclesMap_of_isIso_of_mono _
  exact ShortComplex.epi_homologyMap_of_epi_cyclesMap _

/-- For `i > n`, the inclusion `σ_{≥n}P ⟶ P` induces an isomorphism on `H^i` in `D(R)`. -/
lemma isIso_cohomology_Qmap_ι [HasDerivedCategory (ModuleCat.{v} R)] (n : ℤ)
    (P : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) (hi : n < i) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map
      (DerivedCategory.Q.map (ιmap n P))) := by
  have e := DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) i
  have h1 : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map
        (DerivedCategory.Q.map (ιmap n P))
      = (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map (ιmap n P) :=
    rfl
  rw [h1, NatIso.isIso_map_iff e (ιmap n P), HomologicalComplex.homologyFunctor_map]
  exact isIso_homologyMap_ι n P i hi

/-- The inclusion `σ_{≥n}P ⟶ P` induces an epimorphism on `H^n` in `D(R)`. -/
lemma epi_cohomology_Qmap_ι [HasDerivedCategory (ModuleCat.{v} R)] (n : ℤ)
    (P : CochainComplex (ModuleCat.{v} R) ℤ) :
    Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
      (DerivedCategory.Q.map (ιmap n P))) := by
  have e := DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n
  have h1 : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map
        (DerivedCategory.Q.map (ιmap n P))
      = (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map (ιmap n P) :=
    rfl
  rw [h1, epi_map_iff_of_natIso e (ιmap n P), HomologicalComplex.homologyFunctor_map]
  exact epi_homologyMap_ι n P

end truncGEaux

variable [HasDerivedCategory (ModuleCat.{v} R)]

/-- If `K` is `(m+1)`-pseudo-coherent, this is witnessed by a bounded complex of finite free modules
in degrees `≥ m+1`. -/
theorem pseudoCoherent_witness_truncGE
    (m : ℤ) (K : DerivedCategory (ModuleCat.{v} R))
    {P : CochainComplex (ModuleCat.{v} R) ℤ} (hP : IsBoundedFiniteFree P)
    (α : (DerivedCategory.Q).obj P ⟶ K)
    (hαiso : ∀ i : ℤ, m + 1 < i →
      IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α))
    (hαepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (m + 1)).map α)) :
    ∃ (P' : CochainComplex (ModuleCat.{v} R) ℤ) (_ : IsBoundedFiniteFree P')
      (_ : P'.IsStrictlyGE (m + 1))
      (α' : (DerivedCategory.Q).obj P' ⟶ K),
      (∀ i : ℤ, m + 1 < i →
        IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α')) ∧
      Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (m + 1)).map α') := by
  set P' := truncGEaux.Ptrunc (m + 1) P with hP'def
  obtain ⟨b, hb⟩ := hP.upperBound
  have : P.IsStrictlyLE b := hb
  have hP'bff : IsBoundedFiniteFree P' := by
    refine ⟨⟨m + 1, ?_⟩, ⟨b, ?_⟩, ?_⟩
    · exact truncGEaux.Ptrunc_strictlyGE (m + 1) P
    · exact truncGEaux.Ptrunc_strictlyLE (m + 1) b P
    · intro i
      exact truncGEaux.Ptrunc_finiteFree (m + 1) P (fun j ↦ hP.finiteFree j) i
  have hP'GE : P'.IsStrictlyGE (m + 1) := truncGEaux.Ptrunc_strictlyGE (m + 1) P
  refine ⟨P', hP'bff, hP'GE, DerivedCategory.Q.map (truncGEaux.ιmap (m + 1) P) ≫ α, ?_, ?_⟩
  · intro i hi
    rw [Functor.map_comp]
    have : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map
        (DerivedCategory.Q.map (truncGEaux.ιmap (m + 1) P))) :=
      truncGEaux.isIso_cohomology_Qmap_ι (m + 1) P i hi
    have : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α) := hαiso i hi
    infer_instance
  · rw [Functor.map_comp]
    have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (m + 1)).map
        (DerivedCategory.Q.map (truncGEaux.ιmap (m + 1) P))) :=
      truncGEaux.epi_cohomology_Qmap_ι (m + 1) P
    have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (m + 1)).map α) := hαepi
    infer_instance

/-- Every morphism `Q P ⟶ Q Y` in `D(R)` from a K-projective `P` is `Q γ` for a chain map `γ`. -/
private theorem exists_chainMap_Q_map_eq {P Y : CochainComplex (ModuleCat.{v} R) ℤ}
    [P.IsKProjective] (g : (DerivedCategory.Q).obj P ⟶ (DerivedCategory.Q).obj Y) :
    ∃ γ : P ⟶ Y, (DerivedCategory.Q).map γ = g := by
  have hbij := (Iso.homCongr
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).app P)
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{v} R)).app Y)).bijective.comp
    (CochainComplex.IsKProjective.Qh_map_bijective P
      ((HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).obj Y))
  obtain ⟨φ, hφ⟩ := hbij.surjective g
  obtain ⟨γ, hγ'⟩ :=
    (HomotopyCategory.quotient (ModuleCat.{v} R) (ComplexShape.up ℤ)).map_surjective φ
  refine ⟨γ, ?_⟩
  rw [← hφ, ← hγ']
  simp only [Function.comp_apply, Iso.homCongr_apply, Iso.app_hom, Iso.app_inv,
    DerivedCategory.quotientCompQhIso_hom_naturality, Iso.inv_hom_id_app_assoc]

/-- Let `P` be a K-projective complex in degrees `≥ m+1` and `X` an object of `D(R)` without
cohomology in degrees `≥ m`.  Then every morphism `Q P ⟶ X` is zero. -/
theorem hom_eq_zero_of_isKProjective_isStrictlyGE_isLE
    (m : ℤ) {P : CochainComplex (ModuleCat.{v} R) ℤ}
    (hPkproj : P.IsKProjective)
    (hPstrictGE : P.IsStrictlyGE (m + 1))
    {X : DerivedCategory (ModuleCat.{v} R)} (hXLE : X.IsLE (m - 1))
    (f : (DerivedCategory.Q).obj P ⟶ X) :
    f = 0 := by
  have := hPstrictGE
  obtain ⟨Y, hYLE, ⟨eX⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isLE X (m - 1)
  have := hYLE
  suffices hzero : f ≫ eX.hom = 0 by
    have := congrArg (· ≫ eX.inv) hzero
    simpa using this
  set g : (DerivedCategory.Q).obj P ⟶ (DerivedCategory.Q).obj Y := f ≫ eX.hom with hg
  have hγ : ∃ γ : P ⟶ Y, (DerivedCategory.Q).map γ = g :=
    have := hPkproj
    exists_chainMap_Q_map_eq g
  obtain ⟨γ, hγ⟩ := hγ
  have hγ0 : γ = 0 := by
    apply HomologicalComplex.hom_ext; intro i
    have hz : Limits.IsZero (Y.X i) ∨ Limits.IsZero (P.X i) := by
      rcases le_or_gt m i with h | h
      · left;  exact CochainComplex.isZero_of_isStrictlyLE Y (m - 1) i (by lia)
      · right; exact CochainComplex.isZero_of_isStrictlyGE P (m + 1) i (by lia)
    rcases hz with h | h
    · rw [h.eq_of_tgt (γ.f i) 0]; simp
    · rw [h.eq_of_src (γ.f i) 0]; simp
  rw [← hγ, hγ0, Functor.map_zero]

/-- The mapping cone has homology only in degrees at most `m - 1`. -/
private theorem mappingCone_isLE {m : ℤ} {T : Triangle (DerivedCategory (ModuleCat.{v} R))}
    {E : CochainComplex (ModuleCat.{v} R) ℤ} {β : (DerivedCategory.Q).obj E ⟶ T.obj₂}
    (hβiso : ∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map β))
    (hβepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) m).map β))
    {Cβ : DerivedCategory (ModuleCat R)} {ι : T.obj₂ ⟶ Cβ}
    {δ : Cβ ⟶ (shiftFunctor (DerivedCategory (ModuleCat R)) 1).obj (DerivedCategory.Q.obj E)}
    (hdist : Triangle.mk β ι δ ∈ distinguishedTriangles) : Cβ.IsLE (m - 1) := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  set Tr := Triangle.mk β ι δ with hTr
  have hβepi_i : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map β) := by
    rcases lt_or_eq_of_le (show m ≤ i by lia) with h | h
    · have := hβiso i h; infer_instance
    · rw [← h]; exact hβepi
  have hβmono : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i+1)).map β) := by
    have := hβiso (i+1) (by lia); infer_instance
  have hιzero : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map ι = 0 := by
    have hcomp : (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map β
        ≫ (DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map ι = 0 := by
      rw [← Functor.map_comp,
        show β ≫ ι = Tr.mor₁ ≫ Tr.mor₂ from rfl, comp_distTriang_mor_zero₁₂ Tr hdist]
      simp
    exact (cancel_epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map β)).mp
      (by rw [hcomp]; simp)
  have hδzero : DerivedCategory.HomologySequence.δ Tr i (i+1) rfl = 0 := by
    have hcomp : DerivedCategory.HomologySequence.δ Tr i (i+1) rfl
        ≫ (DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i+1)).map β = 0 :=
      (DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).homologySequenceδ_comp Tr hdist i
          (i+1) rfl
    exact (cancel_mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i+1)).map β)).mp
      (by rw [hcomp]; simp)
  exact (DerivedCategory.HomologySequence.exact₃ Tr hdist i (i+1) rfl).isZero_X₂ hιzero hδzero

/-- Let `T` be a triangle, `P`, `E` bounded complexes of finite free modules, `P` in degrees
`≥ m+1`, `α : Q P ⟶ T.obj₁` a map and `β : Q E ⟶ T.obj₂` a map that is bijective on `H^i` for
`i > m` and surjective on `H^m`.  Then there is a chain map `γ : P ⟶ E` with `Q γ ≫ β = α ≫ T.mor₁`.
-/
theorem exists_chainMap_lift
    (m : ℤ) (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    {P E : CochainComplex (ModuleCat.{v} R) ℤ}
    (hP : IsBoundedFiniteFree P)
    (hPstrictGE : P.IsStrictlyGE (m + 1))
    (α : (DerivedCategory.Q).obj P ⟶ T.obj₁)
    (β : (DerivedCategory.Q).obj E ⟶ T.obj₂)
    (hβiso : ∀ i : ℤ, m < i → IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map β))
    (hβepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) m).map β)) :
    ∃ γ : P ⟶ E, (DerivedCategory.Q).map γ ≫ β = α ≫ T.mor₁ := by
  have := hPstrictGE
  have hPproj : ∀ n : ℤ, Projective (P.X n) := by
    intro n
    obtain ⟨_, hfree⟩ := hP.finiteFree n
    exact ModuleCat.projective_of_free (R := R) (M := P.X n) (Module.Free.chooseBasis R _)
  have hPkproj : P.IsKProjective := by
    obtain ⟨b, hb⟩ := hP.upperBound
    exact CochainComplex.isKProjective_of_projective P b
  obtain ⟨Cβ, ι, δ, hdist⟩ := distinguished_cocone_triangle β
  have hConeLE : Cβ.IsLE (m - 1) := mappingCone_isLE hβiso hβepi hdist
  have hObstr : (α ≫ T.mor₁) ≫ ι = 0 := by
    rw [Category.assoc]
    exact hom_eq_zero_of_isKProjective_isStrictlyGE_isLE m hPkproj hPstrictGE hConeLE
      (α ≫ T.mor₁ ≫ ι)
  obtain ⟨ψ, hψ⟩ := Triangle.coyoneda_exact₂ _ hdist (α ≫ T.mor₁) hObstr
  have hψγ : ∃ γ : P ⟶ E, (DerivedCategory.Q).map γ = ψ :=
    have := hPkproj
    exists_chainMap_Q_map_eq ψ
  obtain ⟨γ, hγ⟩ := hψγ
  refine ⟨γ, ?_⟩
  rw [hγ]
  exact hψ.symm

omit [HasDerivedCategory (ModuleCat R)] in
/-- The mapping cone of a map of bounded finite free complexes is bounded finite free. -/
private theorem mappingCone_isBoundedFiniteFree {P E : CochainComplex (ModuleCat.{v} R) ℤ}
    (hP : IsBoundedFiniteFree P) (hE : IsBoundedFiniteFree E) {γ : P ⟶ E} :
    IsBoundedFiniteFree (CochainComplex.mappingCone γ) := by
  obtain ⟨a, ha⟩ := hP.lowerBound
  obtain ⟨b, hb⟩ := hE.lowerBound
  obtain ⟨a', ha'⟩ := hP.upperBound
  obtain ⟨b', hb'⟩ := hE.upperBound
  refine ⟨⟨min (a - 1) b, ?_⟩, ⟨max (a' - 1) b', ?_⟩, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨CochainComplex.isZero_of_isStrictlyGE P a (i + 1) (by lia),
      CochainComplex.isZero_of_isStrictlyGE E b i (by lia)⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨CochainComplex.isZero_of_isStrictlyLE P a' (i + 1) (by lia),
      CochainComplex.isZero_of_isStrictlyLE E b' i (by lia)⟩
  · intro i
    obtain ⟨hPf, hPfr⟩ := hP.finiteFree (i + 1)
    obtain ⟨hEf, hEfr⟩ := hE.finiteFree i
    have e : (CochainComplex.mappingCone γ).X i ≅ (P.X (i + 1) ⊞ E.X i : ModuleCat R) :=
      HomologicalComplex.homotopyCofiber.XIsoBiprod γ i (i + 1) (by simp)
    have ebp : (P.X (i + 1) ⊞ E.X i : ModuleCat R) ≅
        ModuleCat.of R (↥(P.X (i + 1)) × ↥(E.X i)) := ModuleCat.biprodIsoProd _ _
    have el : (CochainComplex.mappingCone γ).X i ≃ₗ[R] (↥(P.X (i + 1)) × ↥(E.X i)) :=
      (e ≪≫ ebp).toLinearEquiv
    have hf : Module.Free R (↥(P.X (i + 1)) × ↥(E.X i)) := Module.Free.prod R _ _
    have hfin : Module.Finite R (↥(P.X (i + 1)) × ↥(E.X i)) := Module.Finite.prod
    exact ⟨Module.Finite.equiv el.symm, Module.Free.of_equiv el.symm⟩

/-- Let `T` be a distinguished triangle, `P`, `E` bounded complexes of finite free modules and
`γ : P ⟶ E` a chain map with `Q γ ≫ β = α ≫ T.mor₁`.  Then `(α, β)` extends to a morphism to `T`
from a distinguished triangle `(Q P, Q E, Q C)` with `C` a bounded complex of finite free modules.
-/
theorem exists_triangleMorphism_of_lift
    (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles)
    {P E : CochainComplex (ModuleCat.{v} R) ℤ}
    (hP : IsBoundedFiniteFree P) (hE : IsBoundedFiniteFree E)
    (α : (DerivedCategory.Q).obj P ⟶ T.obj₁)
    (β : (DerivedCategory.Q).obj E ⟶ T.obj₂)
    (γ : P ⟶ E)
    (hsq : (DerivedCategory.Q).map γ ≫ β = α ≫ T.mor₁) :
    ∃ (C : CochainComplex (ModuleCat.{v} R) ℤ) (_ : IsBoundedFiniteFree C)
      (S : Triangle (DerivedCategory (ModuleCat.{v} R))) (_ : S ∈ distinguishedTriangles)
      (φ : S ⟶ T) (hS1 : S.obj₁ = (DerivedCategory.Q).obj P)
      (hS2 : S.obj₂ = (DerivedCategory.Q).obj E),
      φ.hom₁ = (eqToHom hS1) ≫ α ∧ φ.hom₂ = (eqToHom hS2) ≫ β ∧
      S.obj₃ = (DerivedCategory.Q).obj C := by
  refine ⟨CochainComplex.mappingCone γ, ?_, ?_⟩
  · exact mappingCone_isBoundedFiniteFree hP hE
  · -- The cone triangle, distinguished under `Q`, completed via TR3.
    set S : Triangle (DerivedCategory (ModuleCat.{v} R)) :=
      DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle γ) with hSdef
    have hS : S ∈ distinguishedTriangles :=
      DerivedCategory.mappingCone_triangle_distinguished γ
    have hS1 : S.obj₁ = (DerivedCategory.Q).obj P := rfl
    have hS2 : S.obj₂ = (DerivedCategory.Q).obj E := rfl
    have sq : S.mor₁ ≫ (eqToHom hS2 ≫ β) = (eqToHom hS1 ≫ α) ≫ T.mor₁ := by
      change (DerivedCategory.Q).map γ ≫ (𝟙 _ ≫ β) = (𝟙 _ ≫ α) ≫ T.mor₁
      rw [Category.id_comp, Category.id_comp]
      exact hsq
    obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism S T hS hT
      (eqToHom hS1 ≫ α) (eqToHom hS2 ≫ β) sq
    exact ⟨S, hS, Triangle.homMk S T (eqToHom hS1 ≫ α) (eqToHom hS2 ≫ β) c sq hc1 hc2,
      hS1, hS2, rfl, rfl, rfl⟩

/-- For a morphism of
distinguished triangles `φ : S ⟶ T`, if at degree `i` the map `H^i(φ.hom₁)` is
epi, `H^i(φ.hom₂)` is iso, `H^{i+1}(φ.hom₁)` is iso and `H^{i+1}(φ.hom₂)` is
mono, then `H^i(φ.hom₃)` is an isomorphism. -/
theorem isIso_homology_of_triangleMorphism
    {S T : Triangle (DerivedCategory (ModuleCat.{v} R))}
    (hS : S ∈ distinguishedTriangles) (hT : T ∈ distinguishedTriangles)
    (φ : S ⟶ T) (i : ℤ)
    (h1 : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₁))
    (h2 : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₂))
    (h1' : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i + 1)).map φ.hom₁))
    (h2' : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i + 1)).map φ.hom₂)) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₃) := by
  exact (DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).isIso_shift_map_hom₃ rfl
    hS hT h1 h2 h1' h2'

/-- For a morphism of
distinguished triangles `φ : S ⟶ T`, if at degree `i` the map `H^i(φ.hom₂)` is
epi, `H^{i+1}(φ.hom₁)` is epi and `H^{i+1}(φ.hom₂)` is mono, then `H^i(φ.hom₃)`
is an epimorphism. -/
theorem epi_homology_of_triangleMorphism
    {S T : Triangle (DerivedCategory (ModuleCat.{v} R))}
    (hS : S ∈ distinguishedTriangles) (hT : T ∈ distinguishedTriangles)
    (φ : S ⟶ T) (i : ℤ)
    (h2 : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₂))
    (h1' : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i + 1)).map φ.hom₁))
    (h2' : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) (i + 1)).map φ.hom₂)) :
    Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₃) := by
  exact (DerivedCategory.homologyFunctor (ModuleCat.{v} R) 0).epi_shift_map_hom₃ rfl
    hS hT h2 h1' h2'

omit [HasDerivedCategory (ModuleCat.{v} R)] in
/-- Helper: `Epi (f ≫ g)` when `f` is an isomorphism and `g` is an epimorphism. -/
theorem epi_isoComp_epi {X Y Z : ModuleCat.{v} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIso f] [Epi g] : Epi (f ≫ g) := by
  have : Epi f := IsIso.epi_of_iso f
  exact epi_comp f g

/-- The third term of the triangle is pseudo-coherent from `m`. -/
private theorem isPseudoCoherentFrom_obj₃ {m : ℤ} {T : Triangle (DerivedCategory (ModuleCat.{v} R))}
    (hT : T ∈ distinguishedTriangles) {E : CochainComplex (ModuleCat R) ℤ}
    (hE : IsBoundedFiniteFree E) {β : DerivedCategory.Q.obj E ⟶ T.obj₂}
    (hβiso : ∀ (i : ℤ), m < i → IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map β))
    (hβepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat R) m).map β))
    {P : CochainComplex (ModuleCat R) ℤ} (hP : IsBoundedFiniteFree P)
    {α : DerivedCategory.Q.obj P ⟶ T.obj₁}
    (hαiso : ∀ (i : ℤ), m + 1 < i → IsIso ((DerivedCategory.homologyFunctor (ModuleCat R) i).map α))
    (hαepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat R) (m + 1)).map α)) {γ : P ⟶ E}
    (hsq : DerivedCategory.Q.map γ ≫ β = α ≫ T.mor₁) : IsPseudoCoherentFrom T.obj₃ m := by
  obtain ⟨C, hC, S, hS, φ, hS1, hS2, hφ1, hφ2, hS3⟩ :=
    exists_triangleMorphism_of_lift T hT hP hE α β γ hsq
  refine ⟨C, hC, (eqToHom hS3.symm) ≫ φ.hom₃, ?_, ?_⟩
  · -- iso on `H^i` for `i > m`
    intro i hi
    rw [Functor.map_comp]
    have key : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map φ.hom₃) := by
      apply isIso_homology_of_triangleMorphism hS hT φ i
      · -- `H^i(α)` epi: iso if `i > m+1`, epi if `i = m+1`
        rw [hφ1, Functor.map_comp]
        rcases lt_or_eq_of_le (by lia : m + 1 ≤ i) with h | h
        · have := hαiso i (by lia)
          have : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α) :=
            IsIso.epi_of_iso _
          exact epi_isoComp_epi _ _
        · subst h; have := hαepi; exact epi_isoComp_epi _ _
      · rw [hφ2, Functor.map_comp]; have := hβiso i (by lia); infer_instance
      · rw [hφ1, Functor.map_comp]; have := hαiso (i+1) (by lia); infer_instance
      · rw [hφ2, Functor.map_comp]; have := hβiso (i+1) (by lia); infer_instance
    infer_instance
  · -- epi on `H^m`
    rw [Functor.map_comp]
    have key : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) m).map φ.hom₃) := by
      apply epi_homology_of_triangleMorphism hS hT φ m
      · rw [hφ2, Functor.map_comp]; have := hβepi; exact epi_isoComp_epi _ _
      · rw [hφ1, Functor.map_comp]; have := hαepi; exact epi_isoComp_epi _ _
      · rw [hφ2, Functor.map_comp]; have := hβiso (m+1) (by lia); infer_instance
    have := key
    exact epi_isoComp_epi _ _

/-- Statement (1). If `K` is `(m+1)`-pseudo-coherent and `L` is
`m`-pseudo-coherent, and `(K, L, M, f, g, h)` is a distinguished triangle, then
`M` is `m`-pseudo-coherent. See also [SGA, 6 I 2.6], [SGA, 6 III 1.4]. -/
@[stacks 064R "(1)"]
theorem isPseudoCoherent_of_distinguished_one
    (m : ℤ) (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles)
    (hK : IsPseudoCoherentFrom T.obj₁ (m + 1))
    (hL : IsPseudoCoherentFrom T.obj₂ m) :
    IsPseudoCoherentFrom T.obj₃ m := by
  obtain ⟨P₀, hP₀, α₀, hα₀iso, hα₀epi⟩ := hK
  obtain ⟨E, hE, β, hβiso, hβepi⟩ := hL
  obtain ⟨P, hP, hPstrictGE, α, hαiso, hαepi⟩ :=
    pseudoCoherent_witness_truncGE m T.obj₁ hP₀ α₀ hα₀iso hα₀epi
  obtain ⟨γ, hsq⟩ := exists_chainMap_lift m T hP hPstrictGE α β hβiso hβepi
  exact isPseudoCoherentFrom_obj₃ hT hE hβiso hβepi hP hαiso hαepi hsq

/-- Statement (2). If `K` and `M` are both `m`-pseudo-coherent, and
`(K, L, M, f, g, h)` is a distinguished triangle, then `L` is
`m`-pseudo-coherent. See also [SGA, 6 I 2.6], [SGA, 6 III 1.4]. See also [SGA, 6 I 2.5]. -/
@[stacks 064R "(2)"]
theorem isPseudoCoherent_of_distinguished_two
    (m : ℤ) (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles)
    (hK : IsPseudoCoherentFrom T.obj₁ m)
    (hM : IsPseudoCoherentFrom T.obj₃ m) :
    IsPseudoCoherentFrom T.obj₂ m := by
  have hrot := inv_rot_of_distTriang T hT
  have hM' : IsPseudoCoherentFrom (T.obj₃⟦(-1 : ℤ)⟧) (m + 1) := by
    have := hM.shift (-1)
    simpa using this
  have := isPseudoCoherent_of_distinguished_one m T.invRotate hrot hM' hK
  simpa using this

/-- Statement (3). If `L` is `(m+1)`-pseudo-coherent and `M` is
`m`-pseudo-coherent, and `(K, L, M, f, g, h)` is a distinguished triangle, then
`K` is `(m+1)`-pseudo-coherent. See also [SGA, 6 I 2.6], [SGA, 6 III 1.4]. -/
@[stacks 064R "(3)"]
theorem isPseudoCoherent_of_distinguished_three
    (m : ℤ) (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distinguishedTriangles)
    (hL : IsPseudoCoherentFrom T.obj₂ (m + 1))
    (hM : IsPseudoCoherentFrom T.obj₃ m) :
    IsPseudoCoherentFrom T.obj₁ (m + 1) := by
  have hrot := rot_of_distTriang T hT
  have hshift : IsPseudoCoherentFrom (T.obj₁⟦(1 : ℤ)⟧) m := by
    have := isPseudoCoherent_of_distinguished_one m T.rotate hrot hL hM
    simpa using this
  have hback : IsPseudoCoherentFrom ((T.obj₁⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) (m + 1) := by
    have := hshift.shift (-1)
    simpa using this
  exact hback.of_iso (shiftShiftNeg T.obj₁ 1)

end PseudoCoherence
