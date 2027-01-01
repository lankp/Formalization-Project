/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PerfectApproximation/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EssentialImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.KoszulLiftSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.DerivedTensor.ShiftedDegreeZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# Approximation by perfect complexes on the spectrum of a ring

Let `R` be a commutative ring, `f₁, …, f_r ∈ R` and `T = V(f₁, …, f_r)`.

## Main definitions

* `AlgebraicGeometry.PerfectApproximation.ApproximationClass`: the objects of `D(𝒪_X)` with
  quasi-coherent cohomology that are `m`-pseudo-coherent and have cohomology supported on `T` in the
  degrees `≥ b`.

## Main results

* `AlgebraicGeometry.PerfectApproximation.hasPerfectApproximation_of_zeroLocus`: approximation holds
  for `(T, E, m)` if `E` has quasi-coherent cohomology, is `m`-pseudo-coherent and has cohomology
  supported on `T` in the degrees `≥ m - r + 1`.
* `AlgebraicGeometry.PerfectApproximation.hasApproximationByPerfectComplexes_spec`: approximation by
  perfect complexes holds on `Spec R`.
* `DCAG.AffineTilde.exists_isAdmissible_koszulPowerTilde_lift_of_isZero_stalk_homology`: if `F` in
  `D(𝒪_{Spec R})` has quasi-coherent cohomology, supported on `T` in the degrees `-r + 1, …, 0`,
  then every morphism `𝒪_{Spec R} ⟶ F` factors through the Koszul complex of
  `f₁^{e+1}, …, f_r^{e+1}` for some `e`.

## References

* [Stacks, Tag 08EQ](https://stacks.math.columbia.edu/tag/08EQ)
* [Stacks, Tag 08E3](https://stacks.math.columbia.edu/tag/08E3)
* [Stacks, Tag 08CD](https://stacks.math.columbia.edu/tag/08CD)
* [Stacks, Tag 08DN](https://stacks.math.columbia.edu/tag/08DN)
* [Stacks, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
* [Stacks, Tag 01PB](https://stacks.math.columbia.edu/tag/01PB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

namespace AlgebraicGeometry

universe w u

/-- If the cohomology of the first object of a distinguished triangle is supported on `T`, and that
of the second is in the degrees `≥ b`, then that of the third is in the degrees `≥ b`. -/
theorem isZero_stalk_homology_obj₃_of_distinguished {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasDerivedCategory.{w} (_root_.SheafOfModules.{u} O)] (T : Set X) (b : ℤ)
    (S : Triangle (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (hS : S ∈ distTriang (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (h₁ : ∀ (i : ℤ) (x : X), x ∉ T →
      IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
          S.obj₁).val.presheaf) x))
    (h₂ : ∀ i : ℤ, b ≤ i → ∀ x : X, x ∉ T →
      IsZero (TopCat.Presheaf.stalk (X := X)
        (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
          S.obj₂).val.presheaf) x))
    (i : ℤ) (hi : b ≤ i) (x : X) (hx : x ∉ T) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor (_root_.SheafOfModules.{u} O) i).obj
        S.obj₃).val.presheaf) x) := by
  rw [← SheafOfModules.isZero_stalkFunctor_obj_iff O x]
  exact ((DerivedCategory.HomologySequence.exact₃ S hS i (i + 1) rfl).map
    (SheafOfModules.stalkFunctor O x)).isZero_of_both_isZero
    ((SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₂ i hi x hx))
    ((SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₁ (i + 1) x hx))

end AlgebraicGeometry

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (X : Scheme.{u})

/-- The cohomology sheaves of a perfect object are quasi-coherent. -/
theorem isQuasicoherent_homology_of_isPerfect (P : DerivedCategory.{u + 1} X.Modules)
    (hP : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) P) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj P).IsQuasicoherent :=
  isQuasicoherentDerived_of_isPseudoCoherent.{u, u + 1} X P
    (((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace
      (X := X.toRingedSpace) P).1 hP).isPseudoCoherent) i

/-- If the stalk of `H^{n+i}(P)` at `x` is zero, then so is that of `Hⁱ(P[n])`. -/
private theorem isZero_stalk_homology_shift {P : DerivedCategory.{u + 1} X.Modules} (n i : ℤ)
    {x : X} (h : IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules (n + i)).obj P).val.presheaf) x)) :
    IsZero (TopCat.Presheaf.stalk (X := X)
      (((DerivedCategory.homologyFunctor X.Modules i).obj (P⟦n⟧)).val.presheaf) x) :=
  h.of_iso ((Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((DCAG.HomologyShift.homologyShiftIso X.Modules n i (n + i) rfl).app P))

/-- If the cohomology sheaves of `P` are quasi-coherent, then so are those of `P[n]`. -/
private theorem isQuasicoherent_homology_shift {P : DerivedCategory.{u + 1} X.Modules}
    (h : ∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj P).IsQuasicoherent) (n i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj (P⟦n⟧)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    ((DCAG.HomologyShift.homologyShiftIso X.Modules n i (n + i) rfl).app P).symm (h (n + i))

/-- A shift of a perfect object with cohomology supported on `T` is perfect with cohomology
supported on `T`. -/
theorem isAdmissible_shift (T : Set X) {P : DerivedCategory.{u + 1} X.Modules}
    (hP : IsAdmissible X T P) (n : ℤ) : IsAdmissible X T (P⟦n⟧) :=
  ⟨DCAG.Cohomology.PerfectComplexTriangles.isPerfect_shift hP.1 n, fun i x hx ↦
    isZero_stalk_homology_shift X n i (hP.2 (n + i) x hx)⟩

/-- The objects of `D(𝒪_X)` with quasi-coherent cohomology that are `m`-pseudo-coherent and whose
cohomology is supported on `T` in the degrees `≥ b`. -/
def ApproximationClass (T : Set X) (m b : ℤ) (F : DerivedCategory.{u + 1} X.Modules) : Prop :=
  (∀ i : ℤ, ((DerivedCategory.homologyFunctor X.Modules i).obj F).IsQuasicoherent) ∧
    RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) F m ∧
      ∀ i : ℤ, b ≤ i → ∀ x : X, x ∉ T →
        IsZero (TopCat.Presheaf.stalk (X := X)
          (((DerivedCategory.homologyFunctor X.Modules i).obj F).val.presheaf) x)

/-- Let `P ⟶ F ⟶ C ⟶ P[1]` be a distinguished triangle such that `P` is perfect with cohomology
supported on `T`. If `F` is in the class `ApproximationClass X T m b`, then so is `C`. -/
theorem approximationClass_obj₃_of_distinguished (T : Set X) (m b : ℤ)
    (S : Triangle (DerivedCategory.{u + 1} X.Modules))
    (hS : S ∈ distTriang (DerivedCategory.{u + 1} X.Modules))
    (h₁ : IsAdmissible X T S.obj₁) (h₂ : ApproximationClass X T m b S.obj₂) :
    ApproximationClass X T m b S.obj₃ := by
  obtain ⟨hqc, hpc, hsupp⟩ := h₂
  refine ⟨?_, ?_, isZero_stalk_homology_obj₃_of_distinguished X.ringCatSheaf T b S hS h₁.2 hsupp⟩
  · exact DerivedCategoryB.derivedCategoryB_mem_obj₂_of_distinguished
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X)
      S.rotate (rot_of_distTriang S hS) hqc
      (DerivedCategoryB.derivedCategoryB_shift_mem _
        (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre X) 1
        (isQuasicoherent_homology_of_isPerfect X S.obj₁ h₁.1))
  · refine RingedSpace.isPseudoCoherentFrom_obj₃_of_distinguished.{u, u + 1} m S hS ?_ hpc
    exact (((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSpace
      (X := X.toRingedSpace) S.obj₁).1 h₁.1).isPseudoCoherent).isPseudoCoherentFrom (m + 1)

/-- Suppose that for every `F` in `ApproximationClass X T m b` with `Hⁱ(F) = 0` for all `i > t`,
where `t ≥ m`, there are a perfect object `P` supported on `T` with `Hⁱ(P) = 0` for all `i > t` and
a morphism `P ⟶ F` that is an epimorphism on `Hᵗ`. Then approximation holds for `(T, E, m)` for
every `E` of the class with cohomology bounded above. -/
theorem hasPerfectApproximation_of_oneStep_approximationClass (T : Set X) (m b : ℤ)
    (hstep : ∀ F : DerivedCategory.{u + 1} X.Modules, ApproximationClass X T m b F →
      ∀ t : ℤ, m ≤ t →
      (∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj F)) →
      ∃ P : DerivedCategory.{u + 1} X.Modules, IsAdmissible X T P ∧
        (∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj P)) ∧
        ∃ α : P ⟶ F, Epi ((DerivedCategory.homologyFunctor X.Modules t).map α))
    (E : DerivedCategory.{u + 1} X.Modules) (hE : ApproximationClass X T m b E) (t : ℤ)
    (hvan : ∀ i : ℤ, t < i → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj E)) :
    HasPerfectApproximation X T E m :=
  hasPerfectApproximation_of_oneStep X T m (ApproximationClass X T m b)
    (fun S hS hA hQ ↦ approximationClass_obj₃_of_distinguished X T m b S hS hA hQ)
    hstep E hE t hvan

end AlgebraicGeometry.PerfectApproximation

namespace DCAG.AffineTilde

open _root_.AlgebraicGeometry

universe w u

variable {R : CommRingCat.{u}} {r : ℕ}

/-! ### Stalks and power torsion -/

/-- If the stalk of `M̃` at a prime is zero, then the prime is not in the support of `M`. -/
theorem notMem_support_of_isZero_stalk_tilde (M : ModuleCat.{u} R) (x : PrimeSpectrum R)
    (h : IsZero ((tilde M).presheaf.stalk x)) : x ∉ Module.support R M := by
  have hs : Subsingleton ((tilde M).presheaf.stalk x) := AddCommGrpCat.subsingleton_of_isZero h
  exact Module.notMem_support_iff'.2
    ((IsLocalizedModule.subsingleton_iff x.asIdeal.primeCompl (tilde.toStalk M x).hom).1 hs)

/-- If the stalks of `M̃` vanish on `D(g)`, then every element of `M` is annihilated by a power of
`g`. -/
theorem exists_pow_smul_eq_zero_of_isZero_stalk_tilde (M : ModuleCat.{u} R) (g : R)
    (h : ∀ x : PrimeSpectrum R, g ∉ x.asIdeal → IsZero ((tilde M).presheaf.stalk x))
    (m : M) : ∃ k : ℕ, g ^ k • m = 0 := by
  have hdisj : Disjoint (↑(PrimeSpectrum.basicOpen g) : Set (PrimeSpectrum R))
      (Module.support R M) :=
    Set.disjoint_left.2 fun p hp ↦
      notMem_support_of_isZero_stalk_tilde M p (h p ((PrimeSpectrum.mem_basicOpen g p).1 hp))
  obtain ⟨a, ha, hm⟩ := LocalizedModule.subsingleton_iff.1
    (LocalizedModule.subsingleton_iff_disjoint.2 hdisj) m
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff a g).1 ha
  exact ⟨k, hm⟩

/-! ### Cohomology of a derived sheafification -/

/-- For `E` in `D(R)` the sheaf `Hⁿ(Ẽ)` is the sheaf of the module `Hⁿ(E)`. -/
theorem nonempty_homology_mapDerivedCategory_tilde_iso
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ (E : DerivedCategory (ModuleCat.{u} R)) (n : ℤ),
      Nonempty ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
          ((tilde.functor R).mapDerivedCategory.obj E) ≅
        (tilde.functor R).obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj E)) := by
  intro _inst E n
  obtain ⟨K, ⟨e⟩⟩ : (DerivedCategory.Q (C := ModuleCat.{u} R)).essImage E :=
    Functor.EssSurj.mem_essImage (F := DerivedCategory.Q) E
  obtain ⟨iso⟩ := nonempty_homology_Q_obj_tildeComplex_iso K n
  exact ⟨(DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso
      ((tilde.functor R).mapDerivedCategory.mapIso e.symm ≪≫
        (tilde.functor R).mapDerivedCategoryFactors.app K) ≪≫ iso ≪≫
    (tilde.functor R).mapIso
      (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} R) n).app K).symm ≪≫
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).mapIso e)⟩

/-- Let `F` in `D(𝒪_{Spec R})` be the object of `E` in `D(R)`. If the cohomology of `F` is supported
on `V(f₁, …, f_r)` in the degrees `-r + 1, …, 0`, then in these degrees every element of `Hⁿ(E)` is
annihilated by a power of `f_i`, for all `i`. -/
theorem forall_exists_pow_smul_eq_zero_of_isZero_stalk_homology
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ (f : Fin r → R) (E : DerivedCategory (ModuleCat.{u} R))
      {F : DerivedCategory (Spec R).Modules},
      ((tilde.functor R).mapDerivedCategory.obj E ≅ F) →
      (∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 → ∀ x : PrimeSpectrum R,
        x ∉ PrimeSpectrum.zeroLocus (Set.range f) →
        IsZero (TopCat.Presheaf.stalk
          (((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).val.presheaf) x)) →
      ∀ i : Fin r, ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 →
        ∀ y : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj E,
          ∃ k : ℕ, f i ^ k • y = 0 := by
  intro _inst f E F hEF hvan i n hn hn' y
  obtain ⟨e⟩ := nonempty_homology_mapDerivedCategory_tilde_iso E n
  refine exists_pow_smul_eq_zero_of_isZero_stalk_tilde _ (f i) (fun x hx ↦ ?_) y
  refine (hvan n hn hn' x fun hmem ↦ hx (hmem ⟨i, rfl⟩)).of_iso ?_
  exact ((Scheme.Modules.toPresheaf (Spec R) ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
      ((DerivedCategory.homologyFunctor (Spec R).Modules n).mapIso hEF.symm ≪≫ e)).symm

/-- An object of `D(𝒪_{Spec R})` with quasi-coherent cohomology is the complex of associated
sheaves of a complex of `R`-modules, at the standard model of the derived category of
`𝒪_{Spec R}`-modules.

This is `DCAG.DerivedQCoh.exists_iso_derivedTildeEquiv_obj_of_isDQCoh`, which is [Stacks,
Tag 06Z0], with its object of `D(R)` replaced by a complex representing it; degreewise
sheafification is the `~` edge of [Stacks, Tag 06Z0] followed by the inclusion of the quasi-coherent
modules, so the two readings of the sheafified complex agree. -/
private theorem exists_iso_Q_obj_mapHomologicalComplex_tilde_of_isQuasicoherent :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ F : DerivedCategory (Spec R).Modules,
      (∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent) →
      ∃ P : CochainComplex (ModuleCat.{u} R) ℤ,
        Nonempty (DerivedCategory.Q.obj
          (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj P) ≅ F) := by
  intro _inst F hF
  let _instMod : HasDerivedCategory.{u + 1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  let _instSheaf : HasDerivedCategory.{u + 1} (_root_.SheafOfModules.{u} (Spec R).ringCatSheaf) :=
    DCAG.DerivedQCoh.hasDerivedCategoryRingCatSheaf (Spec R) _inst
  let _instQCoh : HasDerivedCategory.{u + 1}
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).FullSubcategory :=
    HasDerivedCategory.standard _
  obtain ⟨M, ⟨e⟩⟩ := DCAG.DerivedQCoh.exists_iso_derivedTildeEquiv_obj_of_isDQCoh R F hF
  exact ⟨DerivedCategory.Q.objPreimage M,
    ⟨((tilde.functor R).mapDerivedCategoryFactors.app _).symm ≪≫
      (tilde.functor R).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso M) ≪≫
      ((Dualizing.mapDerivedCategoryCompNatIso _ _ _ (Iso.refl _ : (tildeEquiv (R := R)).functor ⋙
        ObjectProperty.ι (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) ≅
          tilde.functor R)).app M).symm ≪≫ e⟩⟩

/-- Every object of `D(𝒪_{Spec R})` with quasi-coherent cohomology is a derived
sheafification, at the standard model of the derived category of `𝒪_{Spec R}`-modules.

This is essential surjectivity of derived sheafification, [Stacks, Tag 06Z0]: the complex of
associated sheaves of a complex `P` of `R`-modules is the derived sheafification of the class of
`P`, by `CategoryTheory.Functor.mapDerivedCategoryFactors`. -/
theorem exists_iso_mapDerivedCategory_tilde_of_isQuasicoherent_standard
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ F : DerivedCategory (Spec R).Modules,
      (∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent) →
      ∃ E : DerivedCategory (ModuleCat.{u} R),
        Nonempty ((tilde.functor R).mapDerivedCategory.obj E ≅ F) := by
  intro _inst F hF
  obtain ⟨P, ⟨e⟩⟩ := exists_iso_Q_obj_mapHomologicalComplex_tilde_of_isQuasicoherent F hF
  exact ⟨DerivedCategory.Q.obj P, ⟨(tilde.functor R).mapDerivedCategoryFactors.app P ≪≫ e⟩⟩

/-! ### Finitely many generators, sheafified -/

/-- A finite generating family of a module sheafifies to a jointly epimorphic family. If
`g₁, …, g_k` generate the `R`-module `M`, then two morphisms out of `M̃` which agree after
composition with the sheafification of `c ↦ c · g_j` for every `j` are equal.

The linear combination map `Rᵏ → M` is surjective, and it is the sum over `j` of the `j`-th
projection followed by `c ↦ c · g_j`; sheafification is additive and preserves
epimorphisms. -/
theorem eq_of_comp_map_tilde_toSpanSingleton (M : ModuleCat.{u} R) {k : ℕ} (g : Fin k → M)
    (hg : Submodule.span R (Set.range g) = ⊤) {Y : (Spec R).Modules}
    (h₁ h₂ : (tilde.functor R).obj M ⟶ Y)
    (hh : ∀ j : Fin k, (tilde.functor R).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton R M (g j))) ≫ h₁ =
      (tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M (g j))) ≫ h₂) :
    h₁ = h₂ := by
  classical
  have hpe : (tilde.functor R).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction tilde.adjunction
  have hepi : Epi (ModuleCat.ofHom (Fintype.linearCombination R g)) :=
    (ModuleCat.epi_iff_surjective _).2
      ((span_range_eq_top_iff_surjective_fintypeLinearCombination R g).1 hg)
  have hsum : ModuleCat.ofHom (Fintype.linearCombination R g) =
      ∑ j : Fin k, ModuleCat.ofHom (LinearMap.proj (R := R) (φ := fun _ : Fin k ↦ R) j) ≫
        ModuleCat.ofHom (LinearMap.toSpanSingleton R M (g j)) := by
    ext a
    simp [Fintype.linearCombination_apply]
  rw [← cancel_epi ((tilde.functor R).map (ModuleCat.ofHom (Fintype.linearCombination R g))),
    hsum, (tilde.functor R).map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(tilde.functor R).map_comp, Category.assoc, Category.assoc, hh j]

/-! ### Factorization through Koszul complexes -/

/-- Let `F` be an object of `D(𝒪_{Spec R})` with quasi-coherent cohomology, supported on
`V(f₁, …, f_r)` in the degrees `-r + 1, …, 0`. Then every morphism `𝒪_{Spec R} ⟶ F` factors, for
some `e`, through the Koszul complex of `f₁^{e+1}, …, f_r^{e+1}`, which is perfect with cohomology
supported on `V(f₁, …, f_r)`. -/
@[stacks 08E3]
theorem exists_isAdmissible_koszulPowerTilde_lift_of_isZero_stalk_homology
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (f : Fin r → R) :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ F : DerivedCategory (Spec R).Modules,
      (∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).IsQuasicoherent) →
      (∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 → ∀ x : PrimeSpectrum R,
        x ∉ PrimeSpectrum.zeroLocus (Set.range f) →
        IsZero (TopCat.Presheaf.stalk
          (((DerivedCategory.homologyFunctor (Spec R).Modules n).obj F).val.presheaf) x)) →
      ∀ s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ F,
      ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ F,
        PerfectApproximation.IsAdmissible (Spec R) (PrimeSpectrum.zeroLocus (Set.range f))
            (DerivedCategory.Q.obj (koszulPowerTildeComplex f e)) ∧
          s = DerivedCategory.Q.map (koszulPowerUnitTilde f e) ≫ t := by
  intro _inst F hqc hvan s
  obtain ⟨E, ⟨hEF⟩⟩ := exists_iso_mapDerivedCategory_tilde_of_isQuasicoherent_standard F hqc
  exact exists_isAdmissible_koszulPowerTilde_lift f E hEF
    (forall_exists_pow_smul_eq_zero_of_isZero_stalk_homology f E hEF hvan) s

/-! ### The one-step construction in cohomological degree zero -/

/-- Let `G` be an object of `D(𝒪_{Spec R})` with quasi-coherent cohomology. Then there are an
`R`-module `M`, an isomorphism `ν : M̃ ≅ H⁰(G)` and a morphism `θ` from the sheaf of `R` to `H⁰` of
`𝒪_{Spec R}` in degree zero such that for every `m ∈ M` there is a morphism `s : 𝒪_{Spec R} ⟶ G`
with `θ ≫ H⁰(s) = (c ↦ c · m)~ ≫ ν`. -/
private theorem exists_iso_homology_zero_of_isQuasicoherent
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ G : DerivedCategory (Spec R).Modules,
      (∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj G).IsQuasicoherent) →
      ∃ (M : ModuleCat.{u} R)
        (ν : (tilde.functor R).obj M ≅ (DerivedCategory.homologyFunctor (Spec R).Modules 0).obj G)
        (θ : (tilde.functor R).obj (ModuleCat.of R R) ⟶
          (DerivedCategory.homologyFunctor (Spec R).Modules 0).obj
            (DerivedCategory.Q.obj (structureSheafSingleComplex R))),
        ∀ m : M, ∃ s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ G,
          (tilde.functor R).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R M m)) ≫ ν.hom =
            θ ≫ (DerivedCategory.homologyFunctor (Spec R).Modules 0).map s := by
  intro _inst G hqc
  obtain ⟨E, ⟨hEG⟩⟩ := exists_iso_mapDerivedCategory_tilde_of_isQuasicoherent_standard G hqc
  have : PreservesFiniteLimits (tilde.functor R) := AlgebraicGeometry.tilde.preservesFiniteLimits R
  have : PreservesFiniteColimits (tilde.functor R) := preservesFiniteColimits_tildeFunctor R
  let T := (tilde.functor R).mapDerivedCategory (C₁ := ModuleCat.{u} R) (C₂ := (Spec R).Modules)
  let H := DerivedCategory.homologyFunctor (Spec R).Modules 0
  let S := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  obtain ⟨Φ⟩ : Nonempty (T ⋙ H ≅
      DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0 ⋙ tilde.functor R) :=
    ⟨(tilde.functor R).mapDerivedCategoryHomologyIso 0⟩
  obtain ⟨ι⟩ : Nonempty (DerivedCategory.Q.obj (structureSheafSingleComplex R) ≅ T.obj S) :=
    ⟨(DerivedCategory.Q.mapIso (tildeSingleSelfIso R)).symm ≪≫
      ((tilde.functor R).mapDerivedCategoryFactors.app
        (((CochainComplex.singleFunctors (ModuleCat.{u} R)).functor 0).obj
          (ModuleCat.of R R))).symm⟩
  refine ⟨_, (Φ.app E).symm ≪≫ H.mapIso hEG, (tilde.functor R).map
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).inv.app
      (ModuleCat.of R R)) ≫ Φ.inv.app S ≫ H.map ι.inv, fun m ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := (DerivedCategory.homologyFromSingleAddEquiv (ModuleCat.of R R) E 0).surjective
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ m))
  refine ⟨ι.hom ≫ T.map σ ≫ hEG.hom, ?_⟩
  have hnat := Φ.inv.naturality_assoc σ (H.map hEG.hom)
  rw [← hσ]
  refine (congrArg (· ≫ _) ((tilde.functor R).map_comp _ _)).trans ?_
  simp only [Category.assoc, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  refine congrArg (_ ≫ ·) (hnat.trans (congrArg (_ ≫ ·) ?_))
  exact (H.map_comp _ _).symm.trans
    ((H.map_comp _ _).symm.trans (congrArg H.map (ι.inv_hom_id_assoc _))).symm

/-- Let `G` be an object of `D(𝒪_{Spec R})` with quasi-coherent cohomology and `H⁰(G)` of finite
type, such that every morphism `𝒪_{Spec R} ⟶ G` factors through the Koszul complex of powers of
`f₁, …, f_r`. Then there are a perfect object `P` with cohomology supported on `V(f₁, …, f_r)` and
zero in positive degrees, and a morphism `P ⟶ G` that is an epimorphism on `H⁰`. -/
theorem exists_isAdmissible_epi_homology_zero
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (f : Fin r → R) :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ G : DerivedCategory (Spec R).Modules,
      (∀ n : ℤ, ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj G).IsQuasicoherent) →
      (∀ s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ G,
        ∃ e : ℕ, ∃ t : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ G,
          PerfectApproximation.IsAdmissible (Spec R) (PrimeSpectrum.zeroLocus (Set.range f))
              (DerivedCategory.Q.obj (koszulPowerTildeComplex f e)) ∧
            s = DerivedCategory.Q.map (koszulPowerUnitTilde f e) ≫ t) →
      ((DerivedCategory.homologyFunctor (Spec R).Modules 0).obj G).IsFiniteType →
      ∃ P : DerivedCategory (Spec R).Modules,
        PerfectApproximation.IsAdmissible (Spec R)
            (PrimeSpectrum.zeroLocus (Set.range f)) P ∧
          (∀ i : ℤ, 0 < i →
            IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj P)) ∧
          ∃ α : P ⟶ G, Epi ((DerivedCategory.homologyFunctor (Spec R).Modules 0).map α) := by
  intro _inst G hqc hlift hft
  obtain ⟨M, ν, θ, hθ⟩ := exists_iso_homology_zero_of_isQuasicoherent G hqc
  have := hft
  have hfin : Module.Finite R M := (tilde_isFiniteType_iff M).1
    (DCAG.SheafOfModules.isFiniteType_of_iso.{u} ν.symm)
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := (R : Type u)) (M := (M : Type u))
  choose s hs using fun j ↦ hθ (g j)
  choose e t hadm hfact using fun j ↦ hlift (s j)
  refine PerfectApproximation.exists_isAdmissible_epi_homology_of_fin (Spec R)
    (PrimeSpectrum.zeroLocus (Set.range f)) 0 G k
    (fun j ↦ DerivedCategory.Q.obj (koszulPowerTildeComplex f (e j))) hadm
    (fun j i hi ↦ isZero_homology_Q_obj_tildeComplex_extend_seqComplex
      (fun i ↦ f i ^ (e j + 1)) i hi) t fun Y h₁ h₂ hh ↦ ?_
  rw [← cancel_epi ν.hom]
  refine eq_of_comp_map_tilde_toSpanSingleton M g hg _ _ fun j ↦ ?_
  rw [reassoc_of% hs j, reassoc_of% hs j, hfact j, Functor.map_comp, Category.assoc,
    Category.assoc, hh j]

/-! ### The one-step construction in an arbitrary degree -/

/-- Let `F` be an object of the class `ApproximationClass (Spec R) V(f₁, …, f_r) m b` with
`Hⁱ(F) = 0` for all `i > t`, where `t ≥ m`, such that every morphism `𝒪_{Spec R} ⟶ F[t]` factors
through the Koszul complex of powers of `f₁, …, f_r`. Then there are a perfect object `P` with
cohomology supported on `V(f₁, …, f_r)` and zero above the degree `t`, and a morphism `P ⟶ F` that
is an epimorphism on `Hᵗ`. -/
theorem exists_isAdmissible_epi_homology_of_lift
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (f : Fin r → R) (m b : ℤ) :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ F : DerivedCategory (Spec R).Modules,
      PerfectApproximation.ApproximationClass (Spec R)
          (PrimeSpectrum.zeroLocus (Set.range f)) m b F →
      ∀ t : ℤ, m ≤ t →
      (∀ i : ℤ, t < i →
        IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F)) →
      (∀ s : DerivedCategory.Q.obj (structureSheafSingleComplex R) ⟶ F⟦t⟧,
        ∃ e : ℕ, ∃ t' : DerivedCategory.Q.obj (koszulPowerTildeComplex f e) ⟶ F⟦t⟧,
          PerfectApproximation.IsAdmissible (Spec R) (PrimeSpectrum.zeroLocus (Set.range f))
              (DerivedCategory.Q.obj (koszulPowerTildeComplex f e)) ∧
            s = DerivedCategory.Q.map (koszulPowerUnitTilde f e) ≫ t') →
      ∃ P : DerivedCategory (Spec R).Modules,
        PerfectApproximation.IsAdmissible (Spec R)
            (PrimeSpectrum.zeroLocus (Set.range f)) P ∧
          (∀ i : ℤ, t < i →
            IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj P)) ∧
          ∃ α : P ⟶ F, Epi ((DerivedCategory.homologyFunctor (Spec R).Modules t).map α) := by
  intro _inst F hF t hmt hvanF hlift
  obtain ⟨hqc, hpc, -⟩ := hF
  let _instOX : HasDerivedCategory.{u + 1}
    (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace) := _inst
  have hftF : _root_.SheafOfModules.IsFiniteType.{u, u, u}
      ((DerivedCategory.homologyFunctor (Spec R).Modules t).obj F) :=
    RingedSpace.isFiniteType_homology_of_isPseudoCoherentFrom
      (X := (Spec R).toRingedSpace) F t (hpc.mono hmt) hvanF
  have hft : _root_.SheafOfModules.IsFiniteType.{u, u, u}
      ((DerivedCategory.homologyFunctor (Spec R).Modules 0).obj (F⟦t⟧)) :=
    DCAG.SheafOfModules.isFiniteType_of_iso.{u}
      ((DCAG.HomologyShift.homologyShiftIso (Spec R).Modules t 0 t (by ring)).app F).symm
  obtain ⟨P, hP, hvan, α, hα⟩ := exists_isAdmissible_epi_homology_zero f (F⟦t⟧)
    (AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_shift (Spec R) hqc t) hlift hft
  have e := DCAG.HomologyShift.homologyShiftIso (Spec R).Modules (-t) t 0 (by ring)
  refine ⟨P⟦(-t : ℤ)⟧,
    AlgebraicGeometry.PerfectApproximation.isAdmissible_shift (Spec R) _ hP (-t),
    fun i hi ↦ (hvan (-t + i) (by lia)).of_iso
      ((DCAG.HomologyShift.homologyShiftIso (Spec R).Modules (-t) i (-t + i) rfl).app P),
    α⟦(-t : ℤ)⟧' ≫ (shiftFunctorCompIsoId (DerivedCategory (Spec R).Modules) t (-t)
      (add_neg_cancel t)).hom.app F, ?_⟩
  have h : (DerivedCategory.homologyFunctor (Spec R).Modules t).map (α⟦(-t : ℤ)⟧') =
      ((e.app P).hom ≫ (DerivedCategory.homologyFunctor (Spec R).Modules 0).map α) ≫
        (e.app (F⟦t⟧)).symm.hom := (Iso.eq_comp_inv _).2 (e.hom.naturality α)
  rw [Functor.map_comp, h]
  infer_instance

/-- Let `F` be an object of the class `ApproximationClass (Spec R) V(f₁, …, f_r) m (m - r + 1)` with
`Hⁱ(F) = 0` for all `i > t`, where `t ≥ m`. Then there are a perfect object `P` with cohomology
supported on `V(f₁, …, f_r)` and zero above the degree `t`, and a morphism `P ⟶ F` that is an
epimorphism on `Hᵗ`. -/
theorem exists_isAdmissible_epi_homology_of_approximationClass
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] (f : Fin r → R) (m : ℤ) :
    let _inst : HasDerivedCategory (Spec R).Modules := HasDerivedCategory.standard _
    ∀ F : DerivedCategory (Spec R).Modules,
      PerfectApproximation.ApproximationClass (Spec R)
          (PrimeSpectrum.zeroLocus (Set.range f)) m (m - (r : ℤ) + 1) F →
      ∀ t : ℤ, m ≤ t →
      (∀ i : ℤ, t < i →
        IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj F)) →
      ∃ P : DerivedCategory (Spec R).Modules,
        PerfectApproximation.IsAdmissible (Spec R)
            (PrimeSpectrum.zeroLocus (Set.range f)) P ∧
          (∀ i : ℤ, t < i →
            IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj P)) ∧
          ∃ α : P ⟶ F, Epi ((DerivedCategory.homologyFunctor (Spec R).Modules t).map α) := by
  intro _inst F hF t hmt hvanF
  refine exists_isAdmissible_epi_homology_of_lift f m _ F hF t hmt hvanF fun s ↦ ?_
  obtain ⟨hqc, -, hsupp⟩ := hF
  have hvanG : ∀ n : ℤ, -(r : ℤ) + 1 ≤ n → n ≤ 0 → ∀ x : PrimeSpectrum R,
      x ∉ PrimeSpectrum.zeroLocus (Set.range f) →
      IsZero (TopCat.Presheaf.stalk
        (((DerivedCategory.homologyFunctor (Spec R).Modules n).obj (F⟦t⟧)).val.presheaf) x) :=
    fun n hn hn' x hx ↦ AlgebraicGeometry.PerfectApproximation.isZero_stalk_homology_shift
      (Spec R) t n (hsupp (t + n) (by lia) x hx)
  exact exists_isAdmissible_koszulPowerTilde_lift_of_isZero_stalk_homology f (F⟦t⟧)
    (AlgebraicGeometry.PerfectApproximation.isQuasicoherent_homology_shift (Spec R) hqc t)
    hvanG s

end DCAG.AffineTilde

namespace AlgebraicGeometry.PerfectApproximation

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- Let `f₁, …, f_r ∈ R` and `T = V(f₁, …, f_r)`. Approximation holds for `(T, E, m)` if `E` in
`D(𝒪_{Spec R})` has quasi-coherent cohomology, is `m`-pseudo-coherent and has cohomology supported
on `T` in the degrees `≥ m - r + 1`. -/
theorem hasPerfectApproximation_of_zeroLocus (R : CommRingCat.{u}) {r : ℕ} (f : Fin r → R)
    (E : DerivedCategory.{u + 1} (Spec R).Modules) (m : ℤ)
    (hqc : ∀ i : ℤ,
      ((DerivedCategory.homologyFunctor (Spec R).Modules i).obj E).IsQuasicoherent)
    (hpc : RingedSpace.IsPseudoCoherentFrom (X := (Spec R).toRingedSpace) E m)
    (hsupp : ∀ i : ℤ, m - (r : ℤ) + 1 ≤ i → ∀ x : PrimeSpectrum R,
      x ∉ PrimeSpectrum.zeroLocus (Set.range f) →
      IsZero (TopCat.Presheaf.stalk (X := Spec R)
        (((DerivedCategory.homologyFunctor (Spec R).Modules i).obj E).val.presheaf) x)) :
    HasPerfectApproximation (Spec R) (PrimeSpectrum.zeroLocus (Set.range f)) E m := by
  let _instOX : HasDerivedCategory.{u + 1}
    (StrictlyPerfect.OXMod.{u, u} (Spec R).toRingedSpace) := inferInstance
  let _instM : HasDerivedCategory.{u + 1} (ModuleCat.{u} R) := HasDerivedCategory.standard _
  have hcpt : CompactSpace (Spec R).toRingedSpace.carrier :=
    inferInstanceAs (CompactSpace (Spec R))
  obtain ⟨b, hb⟩ := RingedSpace.exists_isZero_homology_of_isPseudoCoherentFrom
    (X := (Spec R).toRingedSpace) E m hpc
  exact hasPerfectApproximation_of_oneStep_approximationClass (Spec R)
    (PrimeSpectrum.zeroLocus (Set.range f)) m (m - (r : ℤ) + 1)
    (fun F hF t hmt hvan ↦
      DCAG.AffineTilde.exists_isAdmissible_epi_homology_of_approximationClass
        f m F hF t hmt hvan)
    E ⟨hqc, hpc, hsupp⟩ (b - 1) (fun i hi ↦ hb i (by lia))

/-- Approximation by perfect complexes holds on `Spec R`. -/
theorem hasApproximationByPerfectComplexes_spec (R : CommRingCat.{u}) :
    HasApproximationByPerfectComplexes (Spec R) := by
  classical
  intro T hT hTc
  obtain ⟨s, hs⟩ := PrimeSpectrum.isCompact_isOpen_iff.1 ⟨hTc.isCompact, hT.isOpen_compl⟩
  set f : Fin s.card → R := fun i ↦ (s.equivFin.symm i : R) with hf
  have hrange : Set.range f = (↑s : Set R) := by
    refine Set.eq_of_subset_of_subset ?_ fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩
      simp [hf]
    · exact ⟨s.equivFin ⟨x, hx⟩, by simp [hf]⟩
  have hTz : T = PrimeSpectrum.zeroLocus (Set.range f) := by
    rw [hrange]
    ext x
    exact (not_iff_not.1 (Set.ext_iff.1 hs x)).symm
  refine ⟨(s.card : ℤ), fun E m hqc hpc hsupp ↦ ?_⟩
  rw [hTz]
  exact hasPerfectApproximation_of_zeroLocus R f E m hqc (hpc.mono (by lia))
    fun i hi x hx ↦ hsupp i x (by lia) (hTz ▸ hx)

end AlgebraicGeometry.PerfectApproximation
