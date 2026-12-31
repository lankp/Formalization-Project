/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/RepresentativeDiagonal.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean
StacksFrontier/Homology/HomComplex/Evaluation/UncurryTranspose.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedInternalHom
public import Preliminaries.MoreOnAlgebra.HomComplex.TensorHomComparison

/-!
# Composition of derived internal Homs on representatives

`R` is a commutative ring.  A K-flat complex computes the derived tensor product, and a K-injective
complex computes `RHom` into it.  On such representatives, the maps of the derived tensor-Hom
adjunction are images of maps of complexes.

## Main definitions

* `DCAG.DerivedHom.DerivedInternalHom.Model.uncurry`: the map `K ⊗ L ⟶ M` that corresponds to
  `K ⟶ Hom^•(L, M)`.
* `DCAG.DerivedHom.DerivedInternalHom.Model.tensorLeftIso`: the total complex `K ⊗ L` represents the
  derived tensor product if `K` is K-flat.

## Main results

* `DCAG.DerivedHom.DerivedInternalHom.Model.homEquiv_map_uncurry`: the derived transpose.
* `DCAG.DerivedHom.DerivedInternalHom.Model.composition_pair_comparison`: composition.
* `DCAG.DerivedHom.DerivedInternalHom.Model.diagonal_injective_model`: the map
  `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)`.

## References

* [Stacks: Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks: Tag 0A65](https://stacks.math.columbia.edu/tag/0A65)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CochainComplex HomComplex DCAG.HomComplex
  DCAG.HomComplex.MonoidalClosed DCAG.HomComplex.TensorHomComparison DCAG.HomComplex.TensorHomMap

universe w u

namespace DCAG.DerivedHom.DerivedInternalHom.Model

variable {R : Type u} [CommRing R]

/-- The map `K ⊗ L ⟶ M` that corresponds to `K ⟶ Hom^•(L, M)`.  It is an abbreviation: this is
`tensorHomEquiv`, in the form in which the derived adjunction needs it. -/
abbrev uncurry {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ HomComplexR R L M) :
    K ⊗ L ⟶ M :=
  tensorHomEquiv K L M f

/-- The value of `uncurry f` on a pure tensor. -/
lemma uncurry_apply {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ HomComplexR R L M)
    (r s t : ℤ) (h : r + s = t) (x : K.X r) (y : L.X s) :
    (uncurry f).f t ((HomologicalComplex.ιTensorObj K L r s t h).hom (x ⊗ₜ[R] y)) =
      (((f.f r).hom x).v s t (by lia)).hom y :=
  tensorHomEquiv_apply f r s t h x y

/-- The map `K ⟶ Hom^•(L, K ⊗ L)` followed by `f` is the transpose of `f`. -/
lemma Phi_postcomp {K L M : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⊗ L ⟶ M) :
    Phi R K L ≫ postcomp R L (K ⊗ L) M f = (tensorHomEquiv K L M).symm f := by
  apply (tensorHomEquiv K L M).injective
  rw [tensorHomEquiv_naturality_right, tensorHomEquiv_Phi, Category.id_comp,
    Equiv.apply_symm_apply]

/-- The map `K ⟶ Hom^•(L, K ⊗ L)` followed by `uncurry f` is `f`. -/
lemma Phi_postcomp_uncurry {K L M : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ HomComplexR R L M) :
    Phi R K L ≫ postcomp R L (K ⊗ L) M (uncurry f) = f := by
  rw [Phi_postcomp, uncurry, Equiv.symm_apply_apply]

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- For `L` K-flat and `I` K-injective, the derived transpose of `f : K ⟶ Hom^•(L, I)` is
`uncurry f`. -/
lemma homEquiv_map_uncurry (K L I : CochainComplex (ModuleCat.{u} R) ℤ) (hL : L.KFlat)
    [I.IsKInjective] (f : K ⟶ HomComplexR R L I) :
    homEquiv (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj I)
        (DerivedCategory.Q.map f ≫ ((adjunction R).homIso L I).inv) =
      ((adjunction R).tensorIso K L hL).hom ≫ DerivedCategory.Q.map (uncurry f) := by
  apply (homEquiv _ _ _).symm.injective
  rw [AddEquiv.symm_apply_apply]
  have h := (adjunction R).homEquiv_symm_map_eq K L I hL (uncurry f)
  rw [Phi_postcomp_uncurry] at h
  exact h.symm

/-- For `L` K-flat and `I` K-injective, the inverse transpose of `uncurry f` is `f`. -/
@[reassoc]
theorem homEquiv_symm_tensorIso_uncurry_comp_homIso (K L I : CochainComplex (ModuleCat.{u} R) ℤ)
    (hL : L.KFlat) [I.IsKInjective] (f : K ⟶ HomComplexR R L I) :
    (homEquiv (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L) (DerivedCategory.Q.obj I)).symm
        (((adjunction R).tensorIso K L hL).hom ≫ DerivedCategory.Q.map (uncurry f)) ≫
        ((adjunction R).homIso L I).hom =
      DerivedCategory.Q.map f := by
  rw [← homEquiv_map_uncurry K L I hL f, AddEquiv.symm_apply_apply, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The inverse of the adjunction bijection is natural in the target. -/
lemma homEquiv_symm_naturality_right {A B C D : DerivedCategory (ModuleCat.{u} R)} (f : C ⟶ D)
    (g : (tensor R).obj (A, B) ⟶ C) :
    (homEquiv A B D).symm (g ≫ f) =
      (homEquiv A B C).symm g ≫ (hom R).map (𝟙 (Opposite.op B), f) := by
  apply (homEquiv A B D).injective
  rw [AddEquiv.apply_symm_apply, (adjunction R).homEquiv_naturality_right,
    AddEquiv.apply_symm_apply]

/-- The inverse of the adjunction bijection is natural in the second object. -/
private lemma homEquiv_symm_naturality_middle {A B B' C : DerivedCategory (ModuleCat.{u} R)}
    (f : B' ⟶ B) (g : (tensor R).obj (A, B) ⟶ C) :
    (homEquiv A B' C).symm ((tensor R).map (𝟙 A, f) ≫ g) =
      (homEquiv A B C).symm g ≫ (hom R).map (f.op, 𝟙 C) := by
  apply (homEquiv A B' C).injective
  rw [(adjunction R).homEquiv_dinaturality, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- The comparison of `Hom^•(-, I)` with `RHom(-, I)` is natural. -/
private lemma homIso_inv_precomp {K K' I : CochainComplex (ModuleCat.{u} R) ℤ} [I.IsKInjective]
    (f : K' ⟶ K) :
    ((adjunction R).homIso K I).inv ≫
        (hom R).map ((DerivedCategory.Q.map f).op, 𝟙 (DerivedCategory.Q.obj I)) =
      DerivedCategory.Q.map (precomp R K' K I f) ≫ ((adjunction R).homIso K' I).inv := by
  have h := (adjunction R).homIso_naturality f (𝟙 I)
  rw [DerivedCategory.Q.map_id, postcomp_id, Category.comp_id] at h
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The derived currying isomorphism on representatives. -/
private lemma curryingIso_inv_comparison (B K I : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) [I.IsKInjective] [(HomComplexR R K I).IsKInjective] :
    ((adjunction R).homIso (B ⊗ K) I).inv ≫
        (hom R).map (((adjunction R).tensorIso B K hK).hom.op, 𝟙 (DerivedCategory.Q.obj I)) ≫
        (curryingIso (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj K)
          (DerivedCategory.Q.obj I)).inv =
      DerivedCategory.Q.map (Currying.curryIso B K I).inv ≫
        ((adjunction R).homIso B (HomComplexR R K I)).inv ≫
        (hom R).map (𝟙 (Opposite.op (DerivedCategory.Q.obj B)),
          ((adjunction R).homIso K I).inv) := by
  let t := (hom R).mapIso (Iso.prod ((adjunction R).tensorIso B K hK).op.symm
    (Iso.refl (DerivedCategory.Q.obj I)))
  let k := (hom R).mapIso (Iso.prod (Iso.refl (Opposite.op (DerivedCategory.Q.obj B)))
    ((adjunction R).homIso K I))
  have h : curryingIso (DerivedCategory.Q.obj B) (DerivedCategory.Q.obj K)
        (DerivedCategory.Q.obj I) ≪≫ t ≪≫ (adjunction R).homIso (B ⊗ K) I =
      k ≪≫ (adjunction R).homIso B (HomComplexR R K I) ≪≫
        DerivedCategory.Q.mapIso (Currying.curryIso B K I) :=
    Iso.ext ((derivedHomCurrying (R := R)).representative_comparison B K I hK)
  have := congr(($h).inv)
  simp only [Iso.trans_inv, Category.assoc] at this
  exact this

/-- For `B` and `K` K-flat and `L` and `J` K-injective, composition of `RHom`s is the image of
composition of Hom complexes. -/
lemma composition_pair_comparison (K L J A B : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (hB : B.KFlat) [L.IsKInjective] [J.IsKInjective] (a : A ⟶ HomComplexR R L J)
    (b : B ⟶ HomComplexR R K L) :
    (tensor R).map (DerivedCategory.Q.map a ≫ ((adjunction R).homIso L J).inv,
          DerivedCategory.Q.map b ≫ ((adjunction R).homIso K L).inv) ≫
        composition (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
          (DerivedCategory.Q.obj J) =
      ((adjunction R).tensorIso A B hB).hom ≫
        DerivedCategory.Q.map ((a ⊗ₘ b) ≫ comp K L J) ≫ ((adjunction R).homIso K J).inv := by
  have := homComplex_isKInjective_of_kFlat K J hK
  let c := (tensorHomEquiv A B _).symm ((a ⊗ₘ b) ≫ comp K L J)
  have hc := homEquiv_map_uncurry A B (HomComplexR R K J) hB c
  rw [uncurry, Equiv.apply_symm_apply] at hc
  rw [composition_map, homEquiv_map_uncurry B K L hK,
    ← Category.assoc ((adjunction R).tensorIso A B hB).hom, ← hc,
    ← (adjunction R).homEquiv_naturality_right]
  congr 1
  have hp := precomp_tensorHomEquiv a b
  rw [← Iso.comp_inv_eq, Category.assoc] at hp
  have hm := (hom R).map_comp
    (show (Opposite.op (DerivedCategory.Q.obj L), DerivedCategory.Q.obj J) ⟶
      (Opposite.op (DerivedCategory.Q.obj (B ⊗ K)), DerivedCategory.Q.obj J) from
      ((DerivedCategory.Q.map (uncurry b)).op, 𝟙 _))
    (show _ ⟶ (Opposite.op ((tensor R).obj (DerivedCategory.Q.obj B, DerivedCategory.Q.obj K)),
      DerivedCategory.Q.obj J) from (((adjunction R).tensorIso B K hK).hom.op, 𝟙 _))
  rw [prod_comp, ← op_comp, Category.comp_id] at hm
  rw [hm, Category.assoc, Category.assoc, reassoc_of% homIso_inv_precomp (I := J) (uncurry b),
    curryingIso_inv_comparison B K J hK, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, hp, Category.assoc]

/-! ## A K-flat left factor -/

/-- The total complex `K ⊗ L` represents the derived tensor product if `K` is K-flat. -/
def tensorLeftIso (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) :
    (tensor R).obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L) :=
  (adjunction R).tensorSwap _ _ ≪≫ (adjunction R).tensorIso L K hK ≪≫
    DerivedCategory.Q.mapIso (DCAG.DerivedHom.Model.complexSwap R L K)

/-- `tensorLeftIso` is natural. -/
lemma tensorLeftIso_naturality {K K' L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : K ⟶ K')
    (g : L ⟶ L') (hK : K.KFlat) (hK' : K'.KFlat) :
    (tensor R).map (DerivedCategory.Q.map f, DerivedCategory.Q.map g) ≫
        (tensorLeftIso K' L' hK').hom =
      (tensorLeftIso K L hK).hom ≫ DerivedCategory.Q.map (f ⊗ₘ g) := by
  let := CochainComplex.Koszul.koszulSymmetric R
  simp only [tensorLeftIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Category.assoc, (adjunction R).tensorSwap_naturality, Category.assoc,
    ← Category.assoc ((tensor R).map _), (adjunction R).tensorIso_naturality g f hK hK']
  simp only [Category.assoc, ← Functor.map_comp]
  exact congr(_ ≫ _ ≫ DerivedCategory.Q.map $(BraidedCategory.braiding_naturality g f))

/-- If both factors are K-flat, `tensorLeftIso` is the comparison for a K-flat right factor. -/
lemma tensorLeftIso_eq (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat) (hL : L.KFlat) :
    tensorLeftIso K L hK = (adjunction R).tensorIso K L hL := by
  let := CochainComplex.Koszul.koszulSymmetric R
  have hb : _ ≫ ((adjunction R).tensorIso L K hK).hom = _ :=
    (adjunction R).tensorSwap_comparison K L hK hL
  apply Iso.ext
  rw [tensorLeftIso, Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, hb,
    Category.assoc, ← Functor.map_comp]
  refine congr(_ ≫ DerivedCategory.Q.map $(SymmetricCategory.symmetry K L)).trans ?_
  rw [DerivedCategory.Q.map_id]
  exact Category.comp_id _

private lemma tensorLeftIso_naturality_right {K L L' : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : L ⟶ L') (hK : K.KFlat) :
    (tensor R).map (𝟙 (DerivedCategory.Q.obj K), DerivedCategory.Q.map g) ≫
        (tensorLeftIso K L' hK).hom =
      (tensorLeftIso K L hK).hom ≫ DerivedCategory.Q.map (K ◁ g) := by
  simpa only [DerivedCategory.Q.map_id, id_tensorHom] using
    tensorLeftIso_naturality (𝟙 K) g hK hK

/-- For `K` K-flat and `I` K-injective, the derived transpose of `f : K ⊗ L ⟶ I`. -/
private lemma homEquiv_symm_map_leftFlat (K L I : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : K.KFlat) [I.IsKInjective] (f : K ⊗ L ⟶ I) :
    (homEquiv (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)
      (DerivedCategory.Q.obj I)).symm
        ((tensorLeftIso K L hK).hom ≫ DerivedCategory.Q.map f) =
      DerivedCategory.Q.map ((tensorHomEquiv K L I).symm f) ≫ ((adjunction R).homIso L I).inv := by
  obtain ⟨P, p, hP, _, hp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution L
  have := (hom R).mapIso ((asIso (DerivedCategory.Q.map p)).op.prod
    (Iso.refl (DerivedCategory.Q.obj I))) |>.isIso_hom
  rw [← cancel_mono ((hom R).mapIso ((asIso (DerivedCategory.Q.map p)).op.prod
    (Iso.refl (DerivedCategory.Q.obj I)))).hom]
  refine (homEquiv_symm_naturality_middle (DerivedCategory.Q.map p) _).symm.trans ?_
  refine .trans ?_ ((Category.assoc _ _ _).trans congr(_ ≫ $(homIso_inv_precomp p))).symm
  rw [← Category.assoc, tensorLeftIso_naturality_right p hK, Category.assoc, ← Functor.map_comp,
    tensorLeftIso_eq K P hK hP, ← Functor.map_comp_assoc]
  apply (homEquiv _ _ _).injective
  rw [AddEquiv.apply_symm_apply, homEquiv_map_uncurry K P I hP, uncurry,
    tensorHomEquiv_naturality_middle, Equiv.apply_symm_apply]

/-- For `K` and `M` K-flat, `I` and `J` K-injective and `q : K ⊗ I ⟶ J`, the map
`K ⊗ᴸ RHom(M, I) ⟶ RHom(M, K ⊗ᴸ I)` followed by `q` is the image of `theta` followed by `q`. -/
lemma diagonal_injective_model (K I M J : CochainComplex (ModuleCat.{u} R) ℤ) (hK : K.KFlat)
    (hM : M.KFlat) [I.IsKInjective] [J.IsKInjective] (q : K ⊗ I ⟶ J) :
    diagonal (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj I) (DerivedCategory.Q.obj M) ≫
        (hom R).map (𝟙 (Opposite.op (DerivedCategory.Q.obj M)),
          (tensorLeftIso K I hK).hom ≫ DerivedCategory.Q.map q) =
      (tensor R).map (𝟙 (DerivedCategory.Q.obj K), ((adjunction R).homIso M I).hom) ≫
        (tensorLeftIso K (HomComplexR R M I) hK).hom ≫
        DerivedCategory.Q.map (theta K I M ≫ postcomp R M (K ⊗ I) J q) ≫
        ((adjunction R).homIso M J).inv := by
  obtain ⟨B, b, hB, _, hb, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution (HomComplexR R M I)
  let e := (tensor R).mapIso ((Iso.refl (DerivedCategory.Q.obj K)).prod
    (asIso (DerivedCategory.Q.map b) ≪≫ ((adjunction R).homIso M I).symm))
  apply (cancel_epi e.hom).1
  simp only [e, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, diagonal, Category.assoc, Prod.mkHom]
  rw [← composition_naturality_target]
  simp only [← Category.assoc, (adjunction R).tensor_map_comp, Category.id_comp,
    Category.comp_id]
  rw [coevaluation, ← homEquiv_symm_naturality_right, Category.id_comp,
    homEquiv_symm_map_leftFlat K I J hK q, composition_pair_comparison M I J K B hM hB]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc ((tensor R).map _), tensorLeftIso_naturality_right b hK,
    tensorLeftIso_eq K B hK hB, Category.assoc, ← Functor.map_comp_assoc,
    ← Phi_postcomp q, tensorHom_def', Category.assoc, comp_whiskerRight, Category.assoc,
    comp_postcomp, reassoc_of% Phi_whiskerRight_comp]

end DCAG.DerivedHom.DerivedInternalHom.Model
