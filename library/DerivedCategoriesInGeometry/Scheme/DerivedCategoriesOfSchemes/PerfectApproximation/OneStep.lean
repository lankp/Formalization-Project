/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/OneStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStepReduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Perfect.KoszulSpreadingOut
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildePseudoCoherent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Perfect objects that map onto the cohomology of highest degree

Let `X` be a scheme, `T ⊆ X` a subset and `F` an object of `D(𝒪_X)`. Finitely many morphisms to `F`
from perfect objects supported on `T` factor through one such morphism. On an affine scheme the
Koszul complex of `f₁, …, f_r` gives a perfect object supported on `V(f₁, …, f_r)`.

## Main results

* `DerivedCategory.exists_comp_eq_of_fin`: finitely many morphisms to `F` from objects of a class
  that is stable in the middle of distinguished triangles factor through one.
* `AlgebraicGeometry.PerfectApproximation.exists_isAdmissible_epi_homology_of_fin`: finitely many
  morphisms from perfect objects supported on `T` that are jointly epimorphic on `Hᵗ` give one that
  is epimorphic on `Hᵗ`.
* `DCAG.AffineTilde.isAdmissible_Q_obj_tildeComplex_extend_seqComplex`: the complex of
  `𝒪_{Spec R}`-modules of the Koszul complex of `f₁, …, f_r` is perfect and has cohomology supported
  on `V(f₁, …, f_r)`.

## References

* [Stacks, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks, Tag 0663](https://stacks.math.columbia.edu/tag/0663)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace DerivedCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- If `Hⁿ` of the outer objects of a distinguished triangle vanishes, then so does `Hⁿ` of the
middle one. -/
theorem isZero_homology_obj₂_of_distinguished (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) (n : ℤ)
    (h₁ : IsZero ((homologyFunctor C n).obj T.obj₁))
    (h₃ : IsZero ((homologyFunctor C n).obj T.obj₃)) :
    IsZero ((homologyFunctor C n).obj T.obj₂) := by
  have hmono : Mono ((homologyFunctor C n).map T.mor₂) :=
    (HomologySequence.mono_homologyMap_mor₂_iff T hT n).2 (h₁.eq_of_src _ _)
  rw [IsZero.iff_id_eq_zero]
  exact (cancel_mono ((homologyFunctor C n).map T.mor₂)).1 (h₃.eq_of_tgt _ _)

/-- Let `R` be a class of objects of the derived category that contains the zero objects and is
stable in the middle of distinguished triangles. Finitely many morphisms to `F` from objects of `R`
without cohomology above the degree `t` factor through one morphism to `F` from such an object. -/
theorem exists_comp_eq_of_fin {F : DerivedCategory C} (R : DerivedCategory C → Prop)
    (hR₀ : ∀ Z : DerivedCategory C, IsZero Z → R Z)
    (hR₂ : ∀ T : Triangle (DerivedCategory C), T ∈ distTriang (DerivedCategory C) →
      R T.obj₁ → R T.obj₃ → R T.obj₂)
    (t : ℤ) (n : ℕ) (P : Fin n → DerivedCategory C) (hP : ∀ j, R (P j))
    (hvan : ∀ (j : Fin n) (i : ℤ), t < i → IsZero ((homologyFunctor C i).obj (P j)))
    (α : ∀ j, P j ⟶ F) :
    ∃ Z : DerivedCategory C, R Z ∧
      (∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj Z)) ∧
        ∃ γ : Z ⟶ F, ∀ j, ∃ u : P j ⟶ Z, u ≫ γ = α j := by
  induction n with
  | zero =>
    exact ⟨0, hR₀ _ (isZero_zero _),
      fun i _ ↦ (homologyFunctor C i).map_isZero (isZero_zero _), 0, fun j ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨Z', hZ', hZ'van, γ', hγ'⟩ := ih (fun k ↦ P k.succ) (fun k ↦ hP k.succ)
      (fun k ↦ hvan k.succ) (fun k ↦ α k.succ)
    refine ⟨P 0 ⊞ Z', ?_, ?_, biprod.desc (α 0) γ', ?_⟩
    · exact hR₂ _ (binaryBiproductTriangle_distinguished (P 0) Z') (hP 0) hZ'
    · intro i hi
      exact isZero_homology_obj₂_of_distinguished _
        (binaryBiproductTriangle_distinguished (P 0) Z') i (hvan 0 i hi) (hZ'van i hi)
    · refine Fin.cases ⟨biprod.inl, by simp⟩ (fun k ↦ ?_)
      obtain ⟨u, hu⟩ := hγ' k
      exact ⟨u ≫ biprod.inr, by rw [Category.assoc, biprod.inr_desc, hu]⟩

/-- Let `R` be as in `exists_comp_eq_of_fin`. If finitely many morphisms to `F` from objects of `R`
without cohomology above the degree `t` are jointly epimorphic on `Hᵗ`, then there is one morphism
to `F` from such an object that is an epimorphism on `Hᵗ`. -/
theorem exists_epi_homology_of_fin {F : DerivedCategory C} (R : DerivedCategory C → Prop)
    (hR₀ : ∀ Z : DerivedCategory C, IsZero Z → R Z)
    (hR₂ : ∀ T : Triangle (DerivedCategory C), T ∈ distTriang (DerivedCategory C) →
      R T.obj₁ → R T.obj₃ → R T.obj₂)
    (t : ℤ) (n : ℕ) (P : Fin n → DerivedCategory C) (hP : ∀ j, R (P j))
    (hvan : ∀ (j : Fin n) (i : ℤ), t < i → IsZero ((homologyFunctor C i).obj (P j)))
    (α : ∀ j, P j ⟶ F)
    (hjoint : ∀ (Y : C) (g₁ g₂ : (homologyFunctor C t).obj F ⟶ Y),
      (∀ j, (homologyFunctor C t).map (α j) ≫ g₁ =
        (homologyFunctor C t).map (α j) ≫ g₂) → g₁ = g₂) :
    ∃ Z : DerivedCategory C, R Z ∧
      (∀ i : ℤ, t < i → IsZero ((homologyFunctor C i).obj Z)) ∧
        ∃ γ : Z ⟶ F, Epi ((homologyFunctor C t).map γ) := by
  obtain ⟨Z, hZ, hZvan, γ, hγ⟩ := exists_comp_eq_of_fin R hR₀ hR₂ t n P hP hvan α
  refine ⟨Z, hZ, hZvan, γ, ⟨fun {Y} g₁ g₂ hg ↦ hjoint Y g₁ g₂ fun j ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := hγ j
  rw [← hu, Functor.map_comp, Category.assoc, Category.assoc, hg]

end DerivedCategory

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- A zero object of `D(𝒪_X)` is perfect with cohomology supported on `T`. -/
theorem isAdmissible_of_isZero (T : Set X) {P : DerivedCategory.{u + 1} X.Modules}
    (hP : IsZero P) : IsAdmissible X T P := by
  refine ⟨RingedSpace.isPerfect_of_isZero.{u, u + 1} (X := X.toRingedSpace) hP,
    fun i x _ ↦ ?_⟩
  refine (SheafOfModules.isZero_stalkFunctor_obj_iff X.ringCatSheaf x _).1 ?_
  have hzero : IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj P) :=
    Functor.map_isZero _ hP
  exact Functor.map_isZero _ hzero

/-- Let `P₁, …, P_n` be perfect objects supported on `T` without cohomology above the degree `t`,
with morphisms to `F` that are jointly epimorphic on `Hᵗ`. Then there is one such object with a
morphism to `F` that is an epimorphism on `Hᵗ`. -/
theorem exists_isAdmissible_epi_homology_of_fin (T : Set X) (t : ℤ)
    (F : DerivedCategory.{u + 1} X.Modules) (n : ℕ)
    (P : Fin n → DerivedCategory.{u + 1} X.Modules) (hP : ∀ j, IsAdmissible X T (P j))
    (hvan : ∀ (j : Fin n) (i : ℤ), t < i →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj (P j)))
    (α : ∀ j, P j ⟶ F)
    (hjoint : ∀ (Y : X.Modules)
      (g₁ g₂ : (DerivedCategory.homologyFunctor X.Modules t).obj F ⟶ Y),
      (∀ j, (DerivedCategory.homologyFunctor X.Modules t).map (α j) ≫ g₁ =
        (DerivedCategory.homologyFunctor X.Modules t).map (α j) ≫ g₂) → g₁ = g₂) :
    ∃ P' : DerivedCategory.{u + 1} X.Modules, IsAdmissible X T P' ∧
      (∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj P')) ∧
        ∃ α' : P' ⟶ F, Epi ((DerivedCategory.homologyFunctor X.Modules t).map α') :=
  DerivedCategory.exists_epi_homology_of_fin (IsAdmissible X T)
    (fun _ hZ ↦ isAdmissible_of_isZero X T hZ)
    (fun S hS h₁ h₃ ↦ isAdmissible_obj₂_of_distinguished X T S hS h₁ h₃)
    t n P hP hvan α hjoint

end AlgebraicGeometry.PerfectApproximation

namespace DCAG.AffineTilde

open _root_.AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {R : CommRingCat.{u}} {r : ℕ}

/-- The terms of the Koszul complex of `f₁, …, f_r`, in the cohomological degrees `-r, …, 0`, are
finite free modules. -/
theorem finite_free_extend_seqComplex_X (f : Fin r → R) (i : ℤ) :
    Module.Finite R (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) ∧
      Module.Free R (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) := by
  classical
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    have hFin : Module.Finite R ((Koszul.seqComplex f).X j) := by
      change Module.Finite R (⋀[R]^j (Fin r → R)); infer_instance
    have hFree : Module.Free R ((Koszul.seqComplex f).X j) := by
      change Module.Free R (⋀[R]^j (Fin r → R)); infer_instance
    have e := ((Koszul.seqComplex f).extendXIso ComplexShape.embeddingDownNat hj).toLinearEquiv
    exact ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩
  · have hz := (Koszul.seqComplex f).isZero_extend_X ComplexShape.embeddingDownNat i
      (by simpa using h)
    have hsub : Subsingleton
        (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact ⟨Module.Finite.of_finite, inferInstance⟩

/-- The Koszul complex of `f₁, …, f_r` has zero terms outside the cohomological degrees `-r, …, 0`.
-/
theorem isZero_extend_seqComplex_X_of_lt_or_lt (f : Fin r → R) (i : ℤ)
    (hi : i < -(r : ℤ) ∨ 0 < i) :
    IsZero (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).X i) := by
  classical
  by_cases h : ∃ j : ℕ, ComplexShape.embeddingDownNat.f j = i
  · obtain ⟨j, hj⟩ := h
    have hr : r < j := by
      change -(j : ℤ) = i at hj
      rcases hi with hi | hi <;> lia
    exact (Koszul.seqComplex_isZero_of_lt f j hr).of_iso
      ((Koszul.seqComplex f).extendXIso ComplexShape.embeddingDownNat hj)
  · exact (Koszul.seqComplex f).isZero_extend_X ComplexShape.embeddingDownNat i (by simpa using h)

/-- The complex of `𝒪_{Spec R}`-modules of the Koszul complex of `f₁, …, f_r` is strictly perfect.
-/
theorem isStrictlyPerfect_tildeComplex_extend_seqComplex (f : Fin r → R) :
    StrictlyPerfect.IsStrictlyPerfect (X := (Spec R).toRingedSpace)
      (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)) := by
  refine isStrictlyPerfect_tildeComplex _ ?_ (finite_free_extend_seqComplex_X f)
  refine Set.Finite.subset (Set.finite_Icc (-(r : ℤ)) 0) fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi
  refine Set.mem_Icc.2 ⟨?_, ?_⟩ <;> by_contra hcon
  · exact hi (isZero_extend_seqComplex_X_of_lt_or_lt f i (Or.inl (by lia)))
  · exact hi (isZero_extend_seqComplex_X_of_lt_or_lt f i (Or.inr (by lia)))

/-- The localization of a module at a submonoid that contains an element annihilating it is zero. -/
theorem subsingleton_of_annihilator_of_isLocalizedModule {A M N : Type*} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (S : Submonoid A)
    (φ : M →ₗ[A] N) [IsLocalizedModule S φ] (a : S)
    (ha : (a : A) ∈ Module.annihilator A M) : Subsingleton N := by
  have hzero (n : N) : n = 0 := by
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S φ n
    refine IsLocalizedModule.smul_injective φ a ?_
    change (a : A) • IsLocalizedModule.mk' φ m s = (a : A) • (0 : N)
    rw [← IsLocalizedModule.mk'_smul, (Module.mem_annihilator.mp ha) m,
      IsLocalizedModule.mk'_zero, smul_zero]
  exact ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩

/-- The stalk of `M̃` at a prime that does not contain an element annihilating `M` is zero. -/
theorem isZero_stalk_tilde_of_annihilator (M : ModuleCat.{u} R) (x : PrimeSpectrum R) (a : R)
    (ha : a ∈ Module.annihilator R M) (hx : a ∉ x.asIdeal) :
    IsZero ((tilde M).presheaf.stalk x) :=
  have : Subsingleton ((tilde M).presheaf.stalk x) :=
    subsingleton_of_annihilator_of_isLocalizedModule x.asIdeal.primeCompl
      (tilde.toStalk M x).hom ⟨a, hx⟩ ha
  AddCommGrpCat.isZero_of_subsingleton _

/-- The cohomology sheaves of the complex of `𝒪_{Spec R}`-modules of a complex `M` of `R`-modules
are the sheaves of the cohomology modules of `M`. -/
theorem nonempty_homology_Q_obj_tildeComplex_iso (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (n : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        (DerivedCategory.Q.obj (tildeComplex M)) ≅
      (tilde.functor R).obj (M.homology n)) :=
  have : PreservesFiniteLimits (tilde.functor R) := AlgebraicGeometry.tilde.preservesFiniteLimits R
  have : PreservesFiniteColimits (tilde.functor R) := preservesFiniteColimits_tildeFunctor R
  ⟨(DerivedCategory.homologyFunctorFactors.{u + 1} (Spec R).Modules n).app
      (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≪≫
    (M.sc n).mapHomologyIso (tilde.functor R)⟩

/-- The sheaves of the homology modules of the Koszul complex vanish in positive cohomological
degrees. -/
private theorem isZero_tilde_homology_extend_seqComplex (f : Fin r → R) (n : ℤ) (hn : 0 < n) :
    IsZero ((tilde.functor R).obj
      (((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat).homology n)) :=
  (tilde.functor R).map_isZero
    (((Koszul.seqComplex f).extend_exactAt ComplexShape.embeddingDownNat n
      (fun j ↦ by simp only [ComplexShape.embeddingDownNat_f]; lia)).isZero_homology)

/-- The complex of `𝒪_{Spec R}`-modules of the Koszul complex has no cohomology in positive degrees.
-/
theorem isZero_homology_Q_obj_tildeComplex_extend_seqComplex (f : Fin r → R) (n : ℤ)
    (hn : 0 < n) :
    IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
      (DerivedCategory.Q.obj
        (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)))) := by
  obtain ⟨e⟩ := nonempty_homology_Q_obj_tildeComplex_iso
    ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat) n
  exact IsZero.of_iso (isZero_tilde_homology_extend_seqComplex f n hn) e

/-- The cohomology of the complex of `𝒪_{Spec R}`-modules of the Koszul complex of `f₁, …, f_r` is
supported on `V(f₁, …, f_r)`. -/
theorem cohomologySupportedOn_Q_obj_tildeComplex_extend_seqComplex (f : Fin r → R) :
    CohomologySupportedOn (Spec R).ringCatSheaf (PrimeSpectrum.zeroLocus (Set.range f))
      (DerivedCategory.Q.obj
        (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))) := by
  classical
  intro n x hx
  obtain ⟨e⟩ := nonempty_homology_Q_obj_tildeComplex_iso
    ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat) n
  set S := Scheme.Modules.toPresheaf (Spec R) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  change IsZero (S.obj ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
    (DerivedCategory.Q.obj
      (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)))))
  refine IsZero.of_iso ?_ (S.mapIso e)
  by_cases hn : n ≤ 0
  · refine IsZero.of_iso ?_ (S.mapIso ((tilde.functor R).mapIso
      ((Koszul.seqComplex f).extendHomologyIso ComplexShape.embeddingDownNat
        (j := (-n).toNat) (j' := n) (by simp only [ComplexShape.embeddingDownNat_f]; lia))))
    have hx' : ¬ ∀ j, f j ∈ x.asIdeal := fun hh ↦ hx (by rintro _ ⟨j, rfl⟩; exact hh j)
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hx'
    exact isZero_stalk_tilde_of_annihilator _ x (f j)
      ((Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator f).2 _
        (Ideal.subset_span ⟨j, rfl⟩)) hj
  · exact S.map_isZero (isZero_tilde_homology_extend_seqComplex f n (not_le.1 hn))

/-- The complex of `𝒪_{Spec R}`-modules of the Koszul complex of `f₁, …, f_r` is a perfect object of
`D(𝒪_{Spec R})`. -/
theorem isPerfect_Q_obj_tildeComplex_extend_seqComplex (f : Fin r → R) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := (Spec R).toRingedSpace)
      (DerivedCategory.Q.obj
        (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))) :=
  RingedSpace.isPerfect_Q_obj_of_isStrictlyPerfect.{u, u + 1} (X := (Spec R).toRingedSpace)
    (isStrictlyPerfect_tildeComplex_extend_seqComplex f)

/-- The complex of `𝒪_{Spec R}`-modules of the Koszul complex of `f₁, …, f_r` is perfect with
cohomology supported on `V(f₁, …, f_r)`. -/
theorem isAdmissible_Q_obj_tildeComplex_extend_seqComplex (f : Fin r → R) :
    PerfectApproximation.IsAdmissible (Spec R) (PrimeSpectrum.zeroLocus (Set.range f))
      (DerivedCategory.Q.obj
        (tildeComplex ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))) :=
  ⟨isPerfect_Q_obj_tildeComplex_extend_seqComplex f,
    cohomologySupportedOn_Q_obj_tildeComplex_extend_seqComplex f⟩

end DCAG.AffineTilde
