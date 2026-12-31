/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedTensorHom.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedBelowCase.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/BoundedTheta.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/PerfectAndCurrying.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedComposition
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.KFlatRepresentative
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)`

`R` is a commutative ring, and `K`, `L`, `M` are objects of `D(R)`.

## Main definitions

* `DCAG.DerivedHom.derivedTensorHomDiagonal`: the map.

## Main results

* `DCAG.DerivedHom.derivedTensorHomDiagonal_natural`: it is natural.
* `DCAG.DerivedTensorHomDiagonal.isIso_derivedTensorHomDiagonal`: it is an isomorphism if `M` or `K`
  is perfect, or if `M` is pseudo-coherent, `L` is bounded below, and `K` has Tor amplitude bounded
  below.

## References

* [Stacks: Tag 0ATK](https://stacks.math.columbia.edu/tag/0ATK)
* [Stacks: Tag 0BYN](https://stacks.math.columbia.edu/tag/0BYN)
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CochainComplex DCAG.HomComplex.TensorHomComparison
  DCAG.HomComplex.TensorHomMap

universe w u

namespace DCAG.DerivedHom

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- **Stacks 0BYN**.  The map
`K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` of the derived category. -/
@[stacks 0BYN]
alias derivedTensorHomDiagonal := DerivedInternalHom.Model.diagonal

/-- **Stacks 0BYN**.  The map is natural in `K`, `L` and `M`. -/
@[stacks 0BYN]
theorem derivedTensorHomDiagonal_natural :
    (∀ {K K' L M : DerivedCategory (ModuleCat R)} (f : K ⟶ K'),
      (DerivedInternalHom.Model.tensor R).map
          (f, 𝟙 ((DerivedInternalHom.Model.hom R).obj (Opposite.op M, L))) ≫
          derivedTensorHomDiagonal K' L M =
        derivedTensorHomDiagonal K L M ≫
          (DerivedInternalHom.Model.hom R).map
            (𝟙 (Opposite.op M), (DerivedInternalHom.Model.tensor R).map (f, 𝟙 L))) ∧
    (∀ {K L L' M : DerivedCategory (ModuleCat R)} (f : L ⟶ L'),
      (DerivedInternalHom.Model.tensor R).map
          (𝟙 K, (DerivedInternalHom.Model.hom R).map (𝟙 (Opposite.op M), f)) ≫
          derivedTensorHomDiagonal K L' M =
        derivedTensorHomDiagonal K L M ≫
          (DerivedInternalHom.Model.hom R).map
            (𝟙 (Opposite.op M), (DerivedInternalHom.Model.tensor R).map (𝟙 K, f))) ∧
    (∀ {K L M M' : DerivedCategory (ModuleCat R)} (f : M' ⟶ M),
      (DerivedInternalHom.Model.tensor R).map
          (𝟙 K, (DerivedInternalHom.Model.hom R).map (f.op, 𝟙 L)) ≫
          derivedTensorHomDiagonal K L M' =
        derivedTensorHomDiagonal K L M ≫
          (DerivedInternalHom.Model.hom R).map
            (f.op, 𝟙 ((DerivedInternalHom.Model.tensor R).obj (K, L)))) :=
  ⟨DerivedInternalHom.Model.diagonal_naturality_tensor,
    DerivedInternalHom.Model.diagonal_naturality_target,
    DerivedInternalHom.Model.diagonal_naturality_source⟩

end DCAG.DerivedHom

namespace DCAG.DerivedTensorHomDiagonal

open DCAG.DerivedHom DerivedInternalHom.Model

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

private lemma isIso_map_prod {C₁ C₂ E : Type*} [Category* C₁] [Category* C₂] [Category* E]
    (F : C₁ × C₂ ⥤ E) {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) [IsIso f] [IsIso g] :
    IsIso (F.map ((f, g) : (X₁, X₂) ⟶ (Y₁, Y₂))) :=
  have : IsIso ((f, g) : (X₁, X₂) ⟶ (Y₁, Y₂)) := (isIso_prod_iff _ _).2 ⟨‹_›, ‹_›⟩
  inferInstance

/-- The diagonal is an isomorphism if it is one for isomorphic objects. -/
private lemma isIso_diagonal_of_iso {K K' L L' M M' : DerivedCategory (ModuleCat.{u} R)}
    (eK : K ≅ K') (eL : L ≅ L') (eM : M ≅ M') [IsIso (diagonal K' L' M')] :
    IsIso (diagonal K L M) := by
  have h₁ : IsIso (diagonal K L' M') := by
    have h := diagonal_naturality_tensor (L := L') (M := M') eK.hom
    have := isIso_map_prod (tensor R) eK.hom (𝟙 ((hom R).obj (Opposite.op M', L')))
    have := isIso_map_prod (tensor R) eK.hom (𝟙 L')
    have := isIso_map_prod (hom R) (𝟙 (Opposite.op M'))
      ((tensor R).map ((eK.hom, 𝟙 L') : (K, L') ⟶ (K', L')))
    exact IsIso.of_isIso_fac_right h.symm
  have h₂ : IsIso (diagonal K L M') := by
    have h := diagonal_naturality_target (K := K) (M := M') eL.hom
    have := isIso_map_prod (hom R) (𝟙 (Opposite.op M')) eL.hom
    have := isIso_map_prod (tensor R) (𝟙 K)
      ((hom R).map ((𝟙 _, eL.hom) : (Opposite.op M', L) ⟶ (Opposite.op M', L')))
    have := isIso_map_prod (tensor R) (𝟙 K) eL.hom
    have := isIso_map_prod (hom R) (𝟙 (Opposite.op M'))
      ((tensor R).map ((𝟙 K, eL.hom) : (K, L) ⟶ (K, L')))
    exact IsIso.of_isIso_fac_right h.symm
  have h := diagonal_naturality_source (K := K) (L := L) eM.hom
  have := isIso_map_prod (hom R) eM.hom.op (𝟙 L)
  have := isIso_map_prod (tensor R) (𝟙 K)
    ((hom R).map ((eM.hom.op, 𝟙 L) : (Opposite.op M', L) ⟶ (Opposite.op M, L)))
  have := isIso_map_prod (hom R) eM.hom.op (𝟙 ((tensor R).obj (K, L)))
  exact IsIso.of_isIso_fac_left h

/-- The diagonal is an isomorphism if `theta` is one on suitable representatives. -/
private lemma isIso_diagonal_of_theta (K I M J : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) (hM : M.KFlat) [I.IsKInjective] [J.IsKInjective] (q : K ⊗ I ⟶ J) [QuasiIso q]
    [QuasiIso (postcomp R M (K ⊗ I) J q)] [IsIso (theta K I M)] :
    IsIso (diagonal (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I)
      (DerivedCategory.Q.obj M)) := by
  let e := (hom R).mapIso (.prod (.refl (Opposite.op (DerivedCategory.Q.obj M)))
    (tensorLeftIso K I hK ≪≫ asIso (DerivedCategory.Q.map q)))
  let a := (tensor R).mapIso (.prod (.refl (DerivedCategory.Q.obj K)) ((adjunction R).homIso M I))
  have h : diagonal (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) (DerivedCategory.Q.obj M) ≫
      e.hom = a.hom ≫ _ := diagonal_injective_model K I M J hK hM q
  rw [Functor.map_comp] at h
  have : IsIso (diagonal (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I)
      (DerivedCategory.Q.obj M) ≫ e.hom) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_right _ e.hom

/-- The same for a K-projective `M`. -/
private lemma isIso_diagonal_of_theta' (K I M : CochainComplex (ModuleCat.{u} R) ℤ) (d : ℤ)
    (hK : K.KFlat) [I.IsKInjective] [M.IsStrictlyLE d] [∀ i, Module.Projective R (M.X i)]
    [IsIso (theta K I M)] :
    IsIso (diagonal (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I)
      (DerivedCategory.Q.obj M)) := by
  obtain ⟨J, q, _, _⟩ := exists_quasiIso_isKInjective (K ⊗ I)
  have := isKProjective_of_projective M d
  have := postcomp_quasiIso_of_isKProjective (P := M) q
  exact isIso_diagonal_of_theta K I M J hK (CochainComplex.KFlat.kFlat_of_flat M d) q

/-- The total tensor product of a bounded complex of finite projective modules and a K-injective
complex is K-injective. -/
private lemma isKInjective_tensor (K I : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    [K.IsStrictlyGE a] [K.IsStrictlyLE b] [∀ i, Module.Finite R (K.X i)]
    [∀ i, Module.Projective R (K.X i)] [I.IsKInjective] : (K ⊗ I).IsKInjective := by
  obtain ⟨N, p, hN⟩ := (LeftDual.exactPairing_iff_bounded_finiteProjective R).2 K
    ⟨a, b, inferInstance, inferInstance⟩ fun _ ↦ ⟨inferInstance, inferInstance⟩
  obtain ⟨_, ⟨c, d, _, _⟩, _, hN, _⟩ :=
    (LeftDual.exactPairing_iff_bounded_finiteProjective R).1 K N p
  have (i : ℤ) := (hN i).2
  let := CochainComplex.Koszul.koszulSymmetric R
  let := p
  let := BraidedCategory.exactPairing_swap K N
  have := homComplex_isKInjective_of_kFlat N I (CochainComplex.KFlat.kFlat_of_flat N d)
  let e : K ⊗ I ≅ HomComplexR R N I := β_ K I ≪≫
    ((tensorRightAdjunction N K).rightAdjointUniq (LeftDual.tensorHomAdjunction N)).app I
  exact isKInjective_of_iso e.symm

private lemma exists_kFlat_model (X : DerivedCategory (ModuleCat.{u} R)) :
    ∃ E : CochainComplex (ModuleCat.{u} R) ℤ,
      E.KFlat ∧ Nonempty (X ≅ DerivedCategory.Q.obj E) := by
  obtain ⟨E, f, hE, _, _, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (DerivedCategory.Q.objPreimage X)
  exact ⟨E, hE, ⟨(asIso (DerivedCategory.Q.map f) ≪≫
    DerivedCategory.Q.objObjPreimageIso X).symm⟩⟩

private lemma isIso_diagonal_of_perfect_source (K L M : DerivedCategory (ModuleCat.{u} R))
    (hM : DCAG.Perfect.IsPerfect M) : IsIso (diagonal K L M) := by
  obtain ⟨P, a, b, _, _, _, _, ⟨eM⟩⟩ := hM
  obtain ⟨E, hE, ⟨eK⟩⟩ := exists_kFlat_model K
  obtain ⟨I, _, ⟨eI⟩⟩ := exists_kInjective_model L
  have := isIso_theta_of_source E I P a b
  have := isIso_diagonal_of_theta' E I P b hE
  exact isIso_diagonal_of_iso eK eI.symm eM

private lemma isIso_diagonal_of_perfect_tensor (K L M : DerivedCategory (ModuleCat.{u} R))
    (hK : DCAG.Perfect.IsPerfect K) : IsIso (diagonal K L M) := by
  obtain ⟨E, a, b, _, _, _, _, ⟨eK⟩⟩ := hK
  obtain ⟨P, hP, ⟨eM⟩⟩ := exists_kFlat_model M
  obtain ⟨I, _, ⟨eI⟩⟩ := exists_kInjective_model L
  have := isKInjective_tensor E I a b
  have := isIso_theta_of_tensor E I P a b
  have : QuasiIso (postcomp R P (E ⊗ I) (E ⊗ I) (𝟙 _)) := by
    rw [postcomp_id]
    infer_instance
  have := isIso_diagonal_of_theta E I P _ (CochainComplex.KFlat.kFlat_of_flat E b) hP (𝟙 _)
  exact isIso_diagonal_of_iso eK eI.symm eM

private lemma isIso_diagonal_of_boundedBelow (K L M : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (hM : DCAG.PseudoCoherence.IsPseudoCoherent M) [L.IsGE b]
    (hK : ∀ (N : ModuleCat.{u} R) (i : ℤ), i < a →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
        ((((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj K).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N))))) :
    IsIso (diagonal K L M) := by
  obtain ⟨E, hE, _, _, ⟨eK⟩⟩ :=
    DCAG.TorAmplitude.hasTorAmplitudeAbove_iff_exists_kFlat_flat_representative_canonical
      K a |>.1 hK
  obtain ⟨F, _, ⟨eF⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE L b
  obtain ⟨J, -, _⟩ := exists_injectiveResolution_isStrictlyGE b F
  have : J.cocomplex.IsKInjective := isKInjective_of_injective J.cocomplex b
  obtain ⟨P, hP, ⟨eM⟩⟩ := hM
  obtain ⟨d, _⟩ := hP.upperBound
  have (i : ℤ) := (hP.finiteFree i).1
  have (i : ℤ) := (hP.finiteFree i).2
  have := isIso_theta_of_boundedBelow E J.cocomplex P a b d
  have := isIso_diagonal_of_theta' E J.cocomplex P d hE
  exact isIso_diagonal_of_iso eK (eF ≪≫ asIso (DerivedCategory.Q.map J.ι)) eM.symm

/-- **Stacks 0ATK**.  The map `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is an isomorphism if `M` is
perfect, or `K` is perfect, or `M` is pseudo-coherent, `L` is bounded below, and `K` has Tor
amplitude in `[a, ∞]`. -/
@[stacks 0ATK, sga "6 I 7.6" "affine case, E perfect"]
theorem isIso_derivedTensorHomDiagonal
    (K L M : DerivedCategory (ModuleCat.{u} R)) (a : ℤ)
    (h : DCAG.Perfect.IsPerfect M ∨ DCAG.Perfect.IsPerfect K ∨
      (DCAG.PseudoCoherence.IsPseudoCoherent M ∧
        (∃ b : ℤ, DerivedCategory.IsGE L b) ∧
        ∀ (N : ModuleCat.{u} R) (i : ℤ), i < a →
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj
            ((((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj K).obj
              ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)))))) :
    IsIso (DCAG.DerivedHom.derivedTensorHomDiagonal K L M) := by
  rcases h with hM | hK | ⟨hM, ⟨b, hb⟩, hK⟩
  · exact isIso_diagonal_of_perfect_source K L M hM
  · exact isIso_diagonal_of_perfect_tensor K L M hK
  · let := hb
    exact isIso_diagonal_of_boundedBelow K L M a b hM hK

end DCAG.DerivedTensorHomDiagonal
