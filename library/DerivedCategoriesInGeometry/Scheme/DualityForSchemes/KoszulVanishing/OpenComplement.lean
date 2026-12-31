/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/KoszulVanishing/OpenComplement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulOrthogonality.Vanishing
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Preliminaries.MoreOnAlgebra.Homotopy

/-!
# The Koszul complex is zero away from its zero locus

Let `A` be a commutative ring and `f₁, …, f_r ∈ A`. The complex on `Spec A` associated with the
Koszul complex of `f₁, …, f_r` is acyclic on `D(f₁) ∪ … ∪ D(f_r)`: at a point of `D(f_i)`,
multiplication by `f_i` is an isomorphism of the stalk that is homotopic to zero.

## Main results

* `DCAG.Koszul.OpenComplement.isIso_stalkFunctor_map_tilde_map_smul_id`: multiplication by `a` is an
  isomorphism of the stalk of an associated module at a point of `D(a)`.
* `DCAG.Koszul.OpenComplement.acyclic_restrict_tilde_extend_seqComplex`: the restricted complex is
  acyclic.
* `DCAG.Koszul.OpenComplement.isZero_derivedRestrict_koszulObject`: the restriction of its class is
  zero.

## References

* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 0663](https://stacks.math.columbia.edu/tag/0663)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w u

namespace DCAG.Koszul.OpenComplement

/-- The functor from `𝒪_X`-modules to presheaves of abelian groups is additive. -/
private instance toPresheaf_additive (X : Scheme.{u}) :
    (Scheme.Modules.toPresheaf X).Additive :=
  inferInstanceAs ((SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.toPresheaf X.ringCatSheaf.obj).Additive)

/-- Multiplication by `a` is an isomorphism of the stalk of the module associated with `M` at a
point of `D(a)`. -/
theorem isIso_stalkFunctor_map_tilde_map_smul_id {R : CommRingCat.{u}}
    (M : ModuleCat.{u} R) (a : R) (x : PrimeSpectrum.Top R)
    (hx : a ∈ x.asIdeal.primeCompl) :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
      (Scheme.Modules.Hom.mapPresheaf (tilde.map (a • 𝟙 M)))) := by
  have hunit := IsLocalizedModule.map_units (tilde.toStalk M x).hom ⟨a, hx⟩
  rw [Module.End.isUnit_iff] at hunit
  have hsmul : ∀ m : (tilde M).presheaf.stalk x,
      ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (Scheme.Modules.Hom.mapPresheaf (tilde.map (a • 𝟙 M)))) m =
      (algebraMap (R : Type u) (Module.End (R : Type u)
        (ModuleCat.of (R : Type u) ((tilde M).presheaf.stalk x))) a) m := by
    intro m
    rw [tilde.toStalk_map (a • 𝟙 M) x m]
    have h1 : (ModuleCat.Hom.hom (a • 𝟙 M)) = a • (LinearMap.id : M →ₗ[R] M) := by simp
    rw [h1, map_smul, IsLocalizedModule.map_id]
    exact (Module.algebraMap_end_apply (R : Type u) (R : Type u)
      (ModuleCat.of (R : Type u) ((tilde M).presheaf.stalk x)) a _).symm
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun m₁ m₂ hm ↦ hunit.1 ?_, fun z ↦ ?_⟩
  · exact (hsmul m₁).symm.trans (hm.trans (hsmul m₂))
  · obtain ⟨m, hm⟩ := hunit.2 z
    exact ⟨m, (hsmul m).trans hm⟩

/-- Extension along an embedding of complex shapes maps `a • 𝟙 K` to `a • 𝟙`. -/
private theorem extendMap_smul_id {R : Type u} [CommRing R] {ι ι' : Type}
    {c : ComplexShape ι} {c' : ComplexShape ι'} (K : HomologicalComplex (ModuleCat.{u} R) c)
    (e : c.Embedding c') (a : R) :
    HomologicalComplex.extendMap (a • 𝟙 K) e = a • 𝟙 (K.extend e) := by
  refine HomologicalComplex.hom_ext _ _ fun i' ↦ ?_
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [HomologicalComplex.extendMap_f _ _ hi]
    simp [Linear.smul_comp, Linear.comp_smul]
  · exact (HomologicalComplex.isZero_extend_X K e i' (by tauto)).eq_of_src _ _

/-- A complex with an automorphism that is homotopic to zero is acyclic. -/
private theorem acyclic_of_homotopy_isIso {C : Type*} [Category C] [Abelian C]
    {K : CochainComplex C ℤ} (φ : K ⟶ K) [IsIso φ] (h : Homotopy φ 0) : K.Acyclic :=
  DCAG.Injectives.acyclic_of_homotopy_id_zero K
    ((Homotopy.ofEq (IsIso.inv_hom_id φ).symm).trans
      ((h.compLeft (inv φ)).trans (Homotopy.ofEq (Limits.comp_zero))))

/-- If multiplication by `a` on a complex `D` of `R`-modules is homotopic to zero, then the stalk of
the associated complex at a point of `D(a)` is acyclic. -/
private theorem acyclic_stalk_of_homotopy {R : CommRingCat.{u}} (a : R)
    (x : (Spec R : Scheme.{u})) (hx : x ∈ PrimeSpectrum.basicOpen a)
    (D : CochainComplex (ModuleCat.{u} R) ℤ) (h : Homotopy (a • 𝟙 D) 0) :
    (((Scheme.Modules.toPresheaf (Spec R) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).obj D)).Acyclic := by
  have hx' : a ∈ Ideal.primeCompl
      (PrimeSpectrum.asIdeal (show PrimeSpectrum (R : Type u) from x)) :=
    (PrimeSpectrum.mem_basicOpen a _).mp hx
  have h3 : Homotopy
      (((Scheme.Modules.toPresheaf (Spec R) ⋙
          TopCat.Presheaf.stalkFunctor Ab.{u} x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 D))) 0 :=
    ((Scheme.Modules.toPresheaf (Spec R) ⋙
        TopCat.Presheaf.stalkFunctor Ab.{u} x).mapHomotopy
      ((tilde.functor R).mapHomotopy h)).trans (Homotopy.ofEq (by simp))
  have (i : ℤ) : IsIso ((((Scheme.Modules.toPresheaf (Spec R) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 D))).f i) :=
    isIso_stalkFunctor_map_tilde_map_smul_id (D.X i) a _ hx'
  have := HomologicalComplex.Hom.isIso_of_components
    (((Scheme.Modules.toPresheaf (Spec R) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ)).map (a • 𝟙 D)))
  exact acyclic_of_homotopy_isIso _ h3

/-- Multiplication by `f i` on the Koszul complex of `f`, as a cochain complex, is homotopic to zero
([Stacks, Tag 0663]). -/
private theorem homotopy_smul_id_extend_seqComplex {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) (i : Fin r) :
    Nonempty (Homotopy (f i • 𝟙 ((Koszul.seqComplex f).extend
      ComplexShape.embeddingDownNat)) 0) := by
  obtain ⟨H⟩ := (Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator f).1 i
  exact ⟨((Homotopy.ofEq (extendMap_smul_id _ _ _).symm).trans
    (H.extend ComplexShape.embeddingDownNat)).trans
      (Homotopy.ofEq (HomologicalComplex.extendMap_zero _ _ _))⟩

open DCAG.Koszul.Truncation in
/-- The complex associated with the Koszul complex of `f₁, …, f_r` is acyclic on
`D(f₁) ∪ … ∪ D(f_r)`. -/
theorem acyclic_restrict_tilde_extend_seqComplex {A : Type u} [CommRing A] {r : ℕ}
    (f : Fin r → A) :
    (((Scheme.Modules.restrictFunctor (openComplement f).ι).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
        (((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat))).Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff]
  refine (AlgebraicGeometry.SheafOfModules.exact_iff_stalkShortComplex_exact
    (openComplement f).toScheme.ringCatSheaf _).2 fun y ↦ ?_
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp y.2
  obtain ⟨H⟩ := homotopy_smul_id_extend_seqComplex f i
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.mapNatIso
    ((((tilde.functor (CommRingCat.of A)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((Koszul.seqComplex f).extend ComplexShape.embeddingDownNat)).sc n)
    (Scheme.Modules.restrictStalkNatIso (openComplement f).ι y))).2
      ((HomologicalComplex.exactAt_iff _ n).1
        (acyclic_stalk_of_homotopy (f i) ((openComplement f).ι y) ?_ _ H n))
  exact (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of A) (f i)) ▸ hi

open DCAG.Koszul.Truncation DCAG.Duality.OpenImmersion in
/-- The restriction to `D(f₁) ∪ … ∪ D(f_r)` of the class of the Koszul complex of `f₁, …, f_r` is
zero. -/
theorem isZero_derivedRestrict_koszulObject {A : Type u} [CommRing A] {r : ℕ} (f : Fin r → A)
    [HasDerivedCategory.{w} (Spec (CommRingCat.of A)).Modules]
    [HasDerivedCategory.{w} (openComplement f).toScheme.Modules] :
    IsZero ((derivedRestrict (openComplement f).ι).obj (koszulObject f)) :=
  isZero_derivedRestrict_koszulObject_of_acyclic f (acyclic_restrict_tilde_extend_seqComplex f)

end DCAG.Koszul.OpenComplement

end
