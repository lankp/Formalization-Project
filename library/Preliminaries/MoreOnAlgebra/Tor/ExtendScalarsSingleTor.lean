/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/ExtendScalarsSingleTor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Composition
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Derived extension of scalars of a module with vanishing Tor

Let `φ : R →+* A` be a homomorphism of commutative rings and `M` an `R`-module with `Torₙ(A, M) = 0`
for `n > 0`. Then extension of scalars carries every quasi-isomorphism from a K-flat complex to
`M[0]` to a quasi-isomorphism: `A ⊗ᴸ_R M` is `A ⊗_R M` in degree zero.

## Main results

* `CochainComplex.DerivedExtensionScalars.quasiIso_extendScalars_map_single_of_isZero_tor`.

## References

* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
* [Stacks Project, Tag 08IB](https://stacks.math.columbia.edu/tag/08IB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedExtensionScalars

variable {R A : Type u} [CommRing R] [CommRing A] (φ : R →+* A)

/-- Let `π : P ⟶ T` and `q : Q ⟶ T` be quasi-isomorphisms with `P` and `Q` K-flat. If extension of
scalars carries `q` to a quasi-isomorphism, then also `π`. -/
theorem quasiIso_extendScalars_map_of_quasiIso_of_kFlat
    {P Q T : CochainComplex (ModuleCat.{u} R) ℤ}
    (hP : CochainComplex.KFlat.{u, u} P) (hQ : CochainComplex.KFlat.{u, u} Q)
    (π : P ⟶ T) (q : Q ⟶ T) [QuasiIso π] [QuasiIso q]
    (hq : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q)) :
    QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map π) := by
  let : HasDerivedCategory (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let : HasDerivedCategory (ModuleCat.{u} A) := HasDerivedCategory.standard _
  let D := totalDerivedExtensionScalars.{u, u, u} φ
  have hcP : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hP
  have hcQ : IsIso (D.comparison.app Q) := D.comparison_isIso_of_kFlat Q hQ
  have hD : ∀ {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) [QuasiIso f],
      IsIso ((DerivedCategory.Q ⋙ D.functor).map f) := fun f ↦ by
    dsimp only [Functor.comp_map]
    infer_instance
  have hEq : IsIso ((extensionOfScalarsComplexGeneral.{u, u, u} φ).map q) := by
    change IsIso (DerivedCategory.Q.map ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hq
  have hT : IsIso (D.comparison.app T) := by
    have hRHS : IsIso (D.comparison.app Q ≫
        (extensionOfScalarsComplexGeneral.{u, u, u} φ).map q) := inferInstance
    rw [← D.comparison.naturality q] at hRHS
    exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _
  have hLHS : IsIso ((DerivedCategory.Q ⋙ D.functor).map π ≫ D.comparison.app T) := inferInstance
  rw [D.comparison.naturality π] at hLHS
  have : IsIso ((extensionOfScalarsComplexGeneral.{u, u, u} φ).map π) :=
    IsIso.of_isIso_comp_left (D.comparison.app P) _
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 this

/-- If `G.map f` is a quasi-isomorphism and `F ≅ G`, then `F.map f` is one. -/
private theorem quasiIso_map_of_iso {V W : Type*} [Category V] [Category W] [Abelian V]
    [Abelian W] {c c' : ComplexShape ℕ}
    {F G : HomologicalComplex V c ⥤ HomologicalComplex W c'} (e : F ≅ G)
    {X Y : HomologicalComplex V c} (f : X ⟶ Y) [QuasiIso (G.map f)] : QuasiIso (F.map f) :=
  (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (e.app X) (e.app Y) (e.hom.naturality f).symm)).2 ‹_›

/-- If `Torₙ(A, M) = 0` for `n > 0`, then extension of scalars carries a projective resolution of
`M` to a quasi-isomorphism. -/
theorem quasiIso_extendScalars_map_projectiveResolution_of_isZero_tor
    (M : ModuleCat.{u} R) (P : ProjectiveResolution M)
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj (baseModule φ)).obj M)) :
    QuasiIso (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
      (ComplexShape.down ℕ)).map P.π) := by
  have h0 : QuasiIso ((((tensoringLeft (ModuleCat.{u} R)).obj (baseModule φ)
      ).mapHomologicalComplex (ComplexShape.down ℕ)).map P.π) :=
    RingTheory.TorIndependence.quasiIso_tensor_map_projectiveResolution_of_isZero_Tor _ _ P h
  have h1 : QuasiIso ((((ModuleCat.extendScalars.{u, u, u} φ ⋙
      ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.down ℕ))).map P.π) :=
    quasiIso_map_of_iso (NatIso.mapHomologicalComplex (ModuleCat.extendRestrictIsoTensorLeft φ)
      (ComplexShape.down ℕ)) P.π
  have h2 : QuasiIso (((ModuleCat.restrictScalars φ).mapHomologicalComplex
      (ComplexShape.down ℕ)).map (((ModuleCat.extendScalars.{u, u, u} φ).mapHomologicalComplex
        (ComplexShape.down ℕ)).map P.π)) :=
    quasiIso_map_of_iso (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.down ℕ))
      P.π
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (ModuleCat.restrictScalars φ)).1 h2

private theorem quasiIso_extendScalars_map_single_of_isZero_tor_aux {R A : Type u} [CommRing R]
    [CommRing A] {φ : R →+* A} {M : ModuleCat.{u} R}
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj (baseModule φ)).obj M))
    {P₀ : ProjectiveResolution M} :
    let q : P₀.complex.extend ComplexShape.embeddingDownNat ⟶
        (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M :=
      HomologicalComplex.extendMap P₀.π ComplexShape.embeddingDownNat ≫
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M 0 0 (by simp)).hom
    QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q) := by
  intro q
  let Ext := ModuleCat.extendScalars.{u, u, u} φ
  have hπ₀ : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.down ℕ)).map P₀.π) :=
    quasiIso_extendScalars_map_projectiveResolution_of_isZero_tor φ M P₀ h
  have hext : QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (HomologicalComplex.extendMap P₀.π ComplexShape.embeddingDownNat)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _
      (Arrow.isoMk
        (HomologicalComplex.mapHomologicalComplexExtendIso Ext P₀.complex
          ComplexShape.embeddingDownNat).symm
        (HomologicalComplex.mapHomologicalComplexExtendIso Ext _
          ComplexShape.embeddingDownNat).symm
        (HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality Ext _ P₀.π
          ComplexShape.embeddingDownNat).symm)).2
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).2 inferInstance)
  change QuasiIso ((Ext.mapHomologicalComplex (ComplexShape.up ℤ)).map q)
  dsimp only [q]
  rw [Functor.map_comp]
  infer_instance

/-- If `Torₙ(A, M) = 0` for `n > 0`, then extension of scalars carries every quasi-isomorphism from
a K-flat complex to `M[0]` to a quasi-isomorphism. -/
theorem quasiIso_extendScalars_map_single_of_isZero_tor
    (M : ModuleCat.{u} R)
    (h : ∀ n : ℕ, 0 < n → IsZero (((Tor (ModuleCat.{u} R) n).obj (baseModule φ)).obj M))
    {P : CochainComplex (ModuleCat.{u} R) ℤ} (hP : CochainComplex.KFlat.{u, u} P)
    (π : P ⟶ (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M)
    [QuasiIso π] :
    QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map π) := by
  let P₀ := projectiveResolution M
  let Ext := ModuleCat.extendScalars.{u, u, u} φ
  let q : P₀.complex.extend ComplexShape.embeddingDownNat ⟶
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj M :=
    HomologicalComplex.extendMap P₀.π ComplexShape.embeddingDownNat ≫
      (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat M 0 0 (by simp)).hom
  have hq : QuasiIso q := by
    have : QuasiIso (HomologicalComplex.extendMap P₀.π ComplexShape.embeddingDownNat) :=
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 P₀.quasiIso
    exact quasiIso_comp _ _
  have hQ : CochainComplex.KFlat.{u, u} (P₀.complex.extend ComplexShape.embeddingDownNat) := by
    have : ∀ n, Module.Flat R ((P₀.complex.extend ComplexShape.embeddingDownNat).X n) := fun n ↦ by
      have : Projective ((P₀.complex.extend ComplexShape.embeddingDownNat).X n) := by
        by_cases hn : ∃ m, ComplexShape.embeddingDownNat.f m = n
        · obtain ⟨m, hm⟩ := hn
          exact Projective.of_iso
            (P₀.complex.extendXIso ComplexShape.embeddingDownNat hm).symm (P₀.projective m)
        · exact (P₀.complex.isZero_extend_X ComplexShape.embeddingDownNat n
            (by simpa using hn)).projective
      have : Module.Projective R ((P₀.complex.extend ComplexShape.embeddingDownNat).X n) :=
        ModuleCat.projective_of_module_projective _
      exact Module.Flat.of_projective
    exact CochainComplex.KFlat.kFlat_of_flat _ 0
  have hExtq : QuasiIso ((CochainComplex.extendScalarsLarge.{u, u, u} φ).map q) :=
    quasiIso_extendScalars_map_single_of_isZero_tor_aux h
  exact quasiIso_extendScalars_map_of_quasiIso_of_kFlat φ hP hQ π q hExtq

end CochainComplex.DerivedExtensionScalars
