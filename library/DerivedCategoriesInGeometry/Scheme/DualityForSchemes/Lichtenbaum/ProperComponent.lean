/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/Lichtenbaum/ProperComponent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverFieldDuality

/-!
# Proper irreducible components and cohomology of top degree

Let `X` be a scheme locally of finite type over a field `k`.  If an irreducible component `Z` of
dimension `d` is proper over `k`, then `H^d(X, i_* ω_Z) ≠ 0` for the dualizing module `ω_Z` of the
proper scheme `Z` ([Stacks, Tag 0FVV]) and `i : Z ⟶ X`. Hence, if `H^d(X, F) = 0` for every
coherent `F`, no irreducible component of dimension `d` is proper over `k`.

## Main results

* `DCAG.Duality.nontrivial_cohomologyOverField_relativeDualizingModule_of_isProper`: `H^{dim X}(X,
  ω_X) ≠ 0` for `X` irreducible and proper over `k`.
* `DCAG.Duality.not_isProper_irreducibleComponent_of_forall_subsingleton_cohomologyOverField`: if
  `H^d(X, F) = 0` for every coherent `F`, no irreducible component of dimension `d` is proper
  ([Stacks, Tag 0G5F], (1) ⇒ (3)).

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
* [Stacks Project, Tag 0G5F](https://stacks.math.columbia.edu/tag/0G5F)
-/

-- The locally small derived categories, which are not global instances.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k]

/-- The dualizing module of an irreducible proper scheme over a field is not zero. -/
theorem not_isZero_relativeDualizingModule_of_isProper {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IrreducibleSpace X] :
    ¬ IsZero (relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) := by
  intro hM
  have hSupp := (relativeDualizingModule_of_isProper f).2.2
  rw [_root_.SheafOfModules.supp_eq_empty_of_isZero hM] at hSupp
  have hComp : (Set.univ : Set X) ∈ irreducibleComponents X := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.mem_singleton _
  have hUniv : topologicalKrullDim (Set.univ : Set X) = topologicalKrullDim X :=
    IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hx : x ∈ ⋃₀ {C ∈ irreducibleComponents X |
      topologicalKrullDim C = topologicalKrullDim X} :=
    Set.mem_sUnion.mpr ⟨Set.univ, ⟨hComp, hUniv⟩, Set.mem_univ x⟩
  rw [← hSupp] at hx
  exact Set.notMem_empty x hx

/-- For `X` irreducible and proper over a field, `H^{dim X}(X, ω_X) ≠ 0`. -/
theorem nontrivial_cohomologyOverField_relativeDualizingModule_of_isProper {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [IrreducibleSpace X] :
    Nontrivial (cohomologyOverField k f
      (relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k))))
      (ENat.toNat ((topologicalKrullDim X).getD 0))) := by
  let M := relativeDualizingModule f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  have : M.IsQuasicoherent := isQuasicoherent_relativeDualizingModule f _ _
  let := Scheme.linearOver f
  rw [← not_subsingleton_iff_nontrivial]
  intro hH
  have hDual : Subsingleton (cohomologyOverField k f M
      (ENat.toNat ((topologicalKrullDim X).getD 0)) →ₗ[k] k) :=
    ⟨fun a b ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  have hId : (𝟙 M : M ⟶ M) = 0 :=
    (dualizingModuleHomEquivOfIsProper f M).injective (hDual.elim _ _)
  exact not_isZero_relativeDualizingModule_of_isProper f ((IsZero.iff_id_eq_zero M).mpr hId)

/-- Let `f : X ⟶ Spec k` be a scheme over a field and `i : Z ⟶ X` a closed immersion with `Z`
irreducible of dimension `d` and proper over `k`.  Then `H^d(X, i_* ω_Z) ≠ 0`. -/
theorem nontrivial_cohomologyOverField_pushforward_relativeDualizingModule {Z X : Scheme.{u}}
    (i : Z ⟶ X) [IsClosedImmersion i] (f : X ⟶ Spec (.of k)) [IsProper (i ≫ f)]
    [IrreducibleSpace Z] (d : ℕ) (hd : topologicalKrullDim Z = d) :
    Nontrivial (cohomologyOverField k f ((Scheme.Modules.pushforward i).obj
      (relativeDualizingModule (i ≫ f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (i ≫ f))
        (DerivedPushforward.derivedStructureSheaf (Spec (.of k))))) d) := by
  have hnat : ENat.toNat ((topologicalKrullDim Z).getD 0) = d := by rw [hd]; rfl
  have h := nontrivial_cohomologyOverField_relativeDualizingModule_of_isProper (i ≫ f)
  rw [hnat] at h
  exact (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f _ d).toLinearEquiv.toEquiv.symm
    |>.nontrivial

/-- **Stacks Project, Tag 0G5F, (1) ⇒ (3).** Let `X` be a scheme locally of finite type over a
field `k`.  If `H^d(X, F) = 0` for every coherent `F`, then no irreducible component of `X` of
dimension `d`, with its reduced structure, is proper over `k`. -/
theorem not_isProper_irreducibleComponent_of_forall_subsingleton_cohomologyOverField
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (d : ℕ) (h : ∀ (F : X.Modules) [F.IsCoherent], Subsingleton (cohomologyOverField k f F d)) :
    ∀ Z : irreducibleComponents X,
      let C := Scheme.IdealSheafData.vanishingIdeal (X := X)
        ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩
      topologicalKrullDim C.subscheme = d → ¬ IsProper (C.subschemeι ≫ f) := by
  intro Z C hdim hproper
  have : IrreducibleSpace C.subscheme :=
    Scheme.IdealSheafData.irreducibleSpace_subscheme X C (by
      rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
      exact Z.2.1)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let M := relativeDualizingModule (C.subschemeι ≫ f)
    (isQuasicoherent_homology_derivedPushforward_of_qcqs (C.subschemeι ≫ f))
    (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))
  have : M.IsCoherent := (relativeDualizingModule_of_isProper (C.subschemeι ≫ f)).1
  have : ((Scheme.Modules.pushforward C.subschemeι).obj M).IsCoherent :=
    isCoherent_pushforward_of_isClosedImmersion C.subschemeι M
  have hne := nontrivial_cohomologyOverField_pushforward_relativeDualizingModule
    C.subschemeι f d hdim
  exact not_subsingleton _ (h ((Scheme.Modules.pushforward C.subschemeι).obj M))

/-- [Stacks, Tag 0G5F], (1) ⇒ (3), for the cohomology `H^d(X, F)` as a module over `Γ(X, 𝒪_X)`. -/
theorem not_isProper_irreducibleComponent_of_forall_isZero_rightDerived
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (d : ℕ) (h : ∀ (F : X.Modules) [F.IsCoherent],
      IsZero (((moduleGlobalSections X).rightDerived d).obj F)) :
    ∀ Z : irreducibleComponents X,
      let C := Scheme.IdealSheafData.vanishingIdeal (X := X)
        ⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩
      topologicalKrullDim C.subscheme = d → ¬ IsProper (C.subschemeι ≫ f) :=
  not_isProper_irreducibleComponent_of_forall_subsingleton_cohomologyOverField k f d
    fun F _ ↦ (ModuleCat.isZero_iff_subsingleton.mp (h F) :)

end DCAG.Duality
