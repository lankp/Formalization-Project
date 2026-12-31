/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveOfIntegralFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.GenericFlatness.GenericFinitePresentation
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Projective
public import Preliminaries.CommutativeAlgebra.Flat.GenericFlatness
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresProd
public import SchemeTheory.MoreOnFlatness.Flat.ProjectiveOfIntegralFibresCompletion

/-!
# Flat algebras with geometrically integral fibres are projective

A flat algebra of finite type over a Noetherian ring with geometrically integral fibre rings is a
projective module over the base.

## Main results

* `Module.Free.exists_ne_zero_of_isReduced`: over a reduced Noetherian ring, an algebra of finite
  type is free over a localization at one nonzero element
* `Module.Projective.of_forall_quotient_tensorProduct_of_isReduced`: the case of a reduced base, if
  the algebra is projective over all quotients by nonzero ideals
* `Module.Projective.baseChange_of_geometricallyIntegral`: the base change to a quotient of the base
  is projective
* `Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres`: the algebra is projective

## References

* [Stacks Project, Tag 05FS](https://stacks.math.columbia.edu/tag/05FS)
* [Stacks Project, Tag 051Z](https://stacks.math.columbia.edu/tag/051Z)
* [Stacks Project, Tag 05A9](https://stacks.math.columbia.edu/tag/05A9)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CommRingCat

open scoped TensorProduct

universe u

/-- Let `A` be a nonzero reduced Noetherian ring and let `C` be an `A`-algebra of finite type. There
is a nonzero `f` in `A` such that `A_f ⊗[A] C` is free over `A_f`. -/
theorem Module.Free.exists_ne_zero_of_isReduced (A C : Type u) [CommRing A] [IsReduced A]
    [Nontrivial A] [CommRing C] [Algebra A C] [Algebra.FiniteType A C] :
    ∃ f : A, f ≠ 0 ∧ Module.Free (Localization.Away f) (Localization.Away f ⊗[A] C) := by
  obtain ⟨U, -, hUd, hU⟩ :=
    Algebra.exists_isOpen_dense_isFinitePresentationFreeAway (R := A) (S := C) (M := C)
  obtain ⟨u, hu⟩ := hUd.nonempty
  obtain ⟨f, hf, -, hfree⟩ := hU u hu
  refine ⟨f, fun hf0 => (PrimeSpectrum.mem_basicOpen _ _).mp hf (hf0 ▸ Submodule.zero_mem _), ?_⟩
  have hloc : IsLocalizedModule (Submonoid.powers f)
      (IsScalarTower.toAlgHom A C
        (Localization (Algebra.algebraMapSubmonoid C (Submonoid.powers f)))).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr inferInstance
  have := hfree.2.2.1
  exact Module.Free.of_equiv
    (((isLocalizedModule_iff_isBaseChange (Submonoid.powers f) (Localization.Away f) _).mp
      hloc).equiv.symm)

/-- For an element `f` of a Noetherian ring `A`, the product of the localization at `f` and the
`f`-adic completion is faithfully flat over `A`. -/
private theorem faithfullyFlat_localizationAway_prod_adicCompletion {A : Type u} [CommRing A]
    [IsNoetherianRing A] (f : A) :
    Module.FaithfullyFlat A (Localization.Away f × AdicCompletion (Ideal.span {f}) A) := by
  refine Module.faithfullyFlat_prod_of_forall_ne_top fun m hm ↦ ?_
  by_cases hfm : f ∈ m
  · exact .inr (AdicCompletion.smul_top_ne_top_of_le _ hm.ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfm)))
  · have hp : (m.map (algebraMap A (Localization.Away f))).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ m hm.isPrime <|
        Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hx ↦ hfm 
          (hm.isPrime.mem_of_pow_mem n (show f ^ n ∈ m from (show f ^ n = _ from hn) ▸ hx))
    refine .inl ?_
    rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
    exact hp.ne_top

/-- Let `A` be a reduced Noetherian ring and let `C` be a flat `A`-algebra of finite type with
geometrically integral fibres. If `D ⊗[A] C` is projective over `D` for every quotient `D` of `A` by
a nonzero ideal, then `C` is projective over `A`. -/
theorem Module.Projective.of_forall_quotient_tensorProduct_of_isReduced (A C : Type u)
    [CommRing A] [CommRing C] [Algebra A C] [IsNoetherianRing A] [IsReduced A]
    [Algebra.FiniteType A C] [Module.Flat A C]
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap A C))))
    (hquot : ∀ (D : Type u) [CommRing D] [Algebra A D],
      Function.Surjective (algebraMap A D) → RingHom.ker (algebraMap A D) ≠ ⊥ →
      Module.Projective D (D ⊗[A] C)) :
    Module.Projective A C := by
  rcases subsingleton_or_nontrivial A with _ | _
  · have : Subsingleton C :=
      subsingleton_of_zero_eq_one (by rw [← map_one (algebraMap A C), ← map_zero (algebraMap A C),
        Subsingleton.elim (0 : A) 1])
    exact Module.Projective.of_subsingleton A C
  obtain ⟨f, hf0, hfree⟩ := Module.Free.exists_ne_zero_of_isReduced A C
  have hspan : Ideal.span {f} ≠ ⊥ := fun hc => hf0 (Ideal.span_singleton_eq_bot.mp hc)
  have hAc : Module.Projective (AdicCompletion (Ideal.span {f}) A)
      (AdicCompletion (Ideal.span {f}) A ⊗[A] C) :=
    Module.Projective.tensorProduct_adicCompletion A C h (Ideal.span {f}) hspan hquot
  have := faithfullyFlat_localizationAway_prod_adicCompletion f
  have : Module.Projective (Localization.Away f × AdicCompletion (Ideal.span {f}) A)
      ((Localization.Away f × AdicCompletion (Ideal.span {f}) A) ⊗[A] C) :=
    Module.Projective.of_prod_tensorProduct _ _ C (have := hfree; inferInstance) hAc
  exact Module.Projective.of_projective_tensorProduct
    (Localization.Away f × AdicCompletion (Ideal.span {f}) A)

/-- Let `R` be a Noetherian ring and let `S` be a flat `R`-algebra of finite type with geometrically
integral fibres. The base change of `S` to a quotient `A` of `R` is projective over `A`. -/
theorem Module.Projective.baseChange_of_geometricallyIntegral (R S : Type u) [CommRing R]
    [CommRing S] [Algebra R S] [IsNoetherianRing R] [Algebra.FiniteType R S] [Module.Flat R S]
    (h : GeometricallyIntegral (Spec.map (ofHom (algebraMap R S)))) (I : Ideal R) :
    ∀ (A : Type u) [CommRing A] [Algebra R A], Function.Surjective (algebraMap R A) →
      RingHom.ker (algebraMap R A) = I → Module.Projective A (A ⊗[R] S) := by
  induction I using WellFoundedGT.induction with | _ I ih
  intro A _ _ hsurj hkerA
  have : IsNoetherianRing A := isNoetherianRing_of_surjective R A (algebraMap R A) hsurj
  have hC : GeometricallyIntegral (Spec.map (ofHom (algebraMap A (A ⊗[R] S)))) :=
    h.baseChange_algebraMap A
  have hquot : ∀ (D : Type u) [CommRing D] [Algebra A D],
      Function.Surjective (algebraMap A D) → RingHom.ker (algebraMap A D) ≠ ⊥ →
      Module.Projective D (D ⊗[A] (A ⊗[R] S)) := by
    intro D _ _ hDs hDk
    let : Algebra R D := ((algebraMap A D).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := ih _ (hkerA ▸ RingHom.ker_lt_ker_of_tower hsurj hDk) D (hDs.comp hsurj) rfl
    exact Module.Projective.of_equiv
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A D D S).symm
  rcases eq_or_ne (nilradical A) ⊥ with hnil | hnil
  · have : IsReduced A := nilradical_eq_bot_iff.mp hnil
    exact Module.Projective.of_forall_quotient_tensorProduct_of_isReduced A _ hC hquot
  · refine Module.Flat.projective_of_projective_tensorProduct_quotient_nilradical A _
      (hquot (A ⧸ nilradical A) ?_ ?_)
    · exact Ideal.Quotient.mk_surjective
    · rwa [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- A flat algebra of finite type over a Noetherian ring with geometrically integral fibre rings is
a projective module. -/
@[stacks 05FS]
theorem Module.Flat.projective_of_finiteType_of_geometricallyIntegral_fibres
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [Algebra.FiniteType R S] [Module.Flat R S]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
        Algebra.TensorProduct.rightAlgebra
      Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField)) :
    Module.Projective R S :=
  have := Module.Projective.baseChange_of_geometricallyIntegral R S
    (geometricallyIntegral_algebraMap_iff_residueField.mpr h) ⊥ R (fun x => ⟨x, rfl⟩)
    (by ext x; simp [Algebra.algebraMap_self, RingHom.mem_ker])
  Module.Projective.of_equiv (TensorProduct.lid R S)

end
