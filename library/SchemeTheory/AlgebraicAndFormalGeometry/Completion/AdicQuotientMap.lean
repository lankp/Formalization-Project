/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/Completion/AdicQuotientMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.IdealPowers
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.HigherDirectImage
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic

/-!
# Ideal-power quotients as a functor of the module and of the ideal

Let `X` be a scheme and let `ℐ, 𝒥 ⊆ 𝒪_X` be quasi-coherent ideal sheaves. A morphism
`f : M ⟶ N` of sheaves of modules carries `𝒥 ⁿ M` into `𝒥 ⁿ N`, so whenever `𝒥 ⁿ ⊆ ℐ ᵐ` it
descends to a map
`M / 𝒥 ⁿ M ⟶ N / ℐ ᵐ N`
on the ideal-power quotients. This file constructs that map, shows that it preserves
epimorphisms, identities, composition and isomorphisms, and gives conditions under which it is an
isomorphism; in particular `M / 𝒥 ⁿ M` is annihilated by `𝒥 ⁿ`.

## Main definitions

* `DCAG.Algebraization.quotientMapOfComap` — the map `M / S ⟶ N / T` induced by a morphism
  `f : M ⟶ N` carrying the submodule `S` of `M` into the submodule `T` of `N`.
* `DCAG.Algebraization.idealPowerQuotientMap` — its ideal-power case
  `M / 𝒥 ⁿ M ⟶ N / ℐ ᵐ N`, available when `𝒥 ⁿ ⊆ ℐ ᵐ`.
* `DCAG.Algebraization.idealPowerQuotientDrop` — the exponent-lowering map
  `M / 𝒥 ᵐ M ⟶ M / 𝒥 ⁿ M` for `n ≤ m`.

## Main results

* `DCAG.Algebraization.idealPowerMultiple_le_of_pow_le` — `𝒥 ⁿ M ⊆ ℐ ᵐ M` when `𝒥 ⁿ ⊆ ℐ ᵐ`.
* `DCAG.Algebraization.epi_cokernel_π_submodule_ι` — a quotient projection is an epimorphism,
  at the `X.Modules` presentation.
* `DCAG.Algebraization.idealPowerQuotientMap_id`, `idealPowerQuotientMap_comp`,
  `epi_idealPowerQuotientMap` and `isIso_idealPowerQuotientMap` — functoriality in the module.
* `DCAG.Algebraization.isQuasicoherent_idealPowerQuotient` and
  `isCoherent_idealPowerQuotient` — the quotient inherits quasi-coherence, and coherence over a
  locally Noetherian scheme.
* `DCAG.Algebraization.idealPowerMultiple_idealPowerQuotient_eq_bot` — the ideal-power quotient
  is annihilated by the same ideal power.

## Implementation notes

`AlgebraicGeometry.Scheme.Modules` is a `def` for `SheafOfModules X.ringCatSheaf`, and the two
presentations carry separately declared category instances. Composites below therefore name the
category with `(C := X.Modules)`, and submodule inclusions and the induced maps between subsheaves
are restated at that presentation (`submoduleMapOfComap`, `epi_cokernel_π_submodule_ι`).

## References

* [Stacks Project, Tag 0EHR](https://stacks.math.columbia.edu/tag/0EHR)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

variable {X : Scheme.{u}}

/-- The projection onto the quotient by a submodule is an epimorphism. -/
public instance epi_cokernel_π_submodule_ι {M : X.Modules} (S : M.Submodule) :
    Epi (cokernel.π (C := X.Modules) S.ι) := by
  change Epi (Cofork.ofπ (cokernel.π (C := X.Modules) S.ι)
    ((cokernel.condition (C := X.Modules) S.ι).trans zero_comp.symm)).π
  exact Cofork.IsColimit.epi (cokernelIsCokernel _)

/-! ### Comparing ideal-power multiples for different ideals -/

/-- A containment `𝒥 ⁿ ⊆ ℐ ᵐ` of ideal sheaves is inherited by the subsheaves they cut out of a
sheaf of modules: `𝒥 ⁿ M ⊆ ℐ ᵐ M`. -/
public theorem idealPowerMultiple_le_of_pow_le {I J : X.IdealSheafData} {m n : ℕ}
    (h : J ^ n ≤ I ^ m) (M : X.Modules) :
    idealPowerMultiple J n M ≤ idealPowerMultiple I m M := by
  refine (idealPowerMultiple_le_iff J n M _).2 fun U ↦ ?_
  refine (Submodule.smul_mono_left ?_).trans ((idealPowerMultiple_le_iff I m M _).1 le_rfl U)
  simpa using h U

/-- A morphism `f : M ⟶ N` carries `𝒥 ⁿ M` into the preimage of `ℐ ᵐ N` as soon as
`𝒥 ⁿ ⊆ ℐ ᵐ`. -/
public theorem idealPowerMultiple_le_sheafSubmoduleComap_of_pow_le {I J : X.IdealSheafData}
    {m n : ℕ} (h : J ^ n ≤ I ^ m) {M N : X.Modules} (f : M ⟶ N) :
    idealPowerMultiple J n M ≤
      AlgebraicGeometry.sheafSubmoduleComap f (idealPowerMultiple I m N) := by
  refine (idealPowerMultiple_le_sheafSubmoduleComap J n f (idealPowerMultiple J n N)
    le_rfl).trans (SheafOfModules.Submodule.le_iff.mpr fun U ↦ ?_)
  exact Submodule.comap_mono
    (SheafOfModules.Submodule.le_iff.mp (idealPowerMultiple_le_of_pow_le h N) U)

/-! ### Quotients are functorial in the module -/

/-- `AlgebraicGeometry.sheafSubmoduleMap`, at the `X.Modules` presentation of the category of
sheaves of modules on `X`. -/
public def submoduleMapOfComap {M N : X.Modules} (f : M ⟶ N) (S : M.Submodule) (T : N.Submodule)
    (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    (S.toSheafOfModules : X.Modules) ⟶ (T.toSheafOfModules : X.Modules) :=
  AlgebraicGeometry.sheafSubmoduleMap f S T h

/-- The restriction of `f` to subsheaves is compatible with the inclusions into the ambient
sheaves. -/
public theorem submoduleMapOfComap_comp_ι {M N : X.Modules} (f : M ⟶ N) (S : M.Submodule)
    (T : N.Submodule) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    submoduleMapOfComap f S T h ≫ (T.ι : (T.toSheafOfModules : X.Modules) ⟶ N) =
      (S.ι : (S.toSheafOfModules : X.Modules) ⟶ M) ≫ f :=
  AlgebraicGeometry.sheafSubmoduleMap_comp_ι f S T h

/-- The map `M / S ⟶ N / T` on sheaf quotients induced by a morphism `f : M ⟶ N` which carries
the submodule `S` of `M` into the submodule `T` of `N`. -/
public def quotientMapOfComap {M N : X.Modules} {S : M.Submodule} {T : N.Submodule}
    (f : M ⟶ N) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    cokernel (C := X.Modules) S.ι ⟶ cokernel (C := X.Modules) T.ι :=
  cokernel.desc (C := X.Modules) S.ι (f ≫ cokernel.π (C := X.Modules) T.ι)
    (((Category.assoc (obj := X.Modules) (S.ι : (S.toSheafOfModules : X.Modules) ⟶ M) f
          (cokernel.π (C := X.Modules) T.ι)).symm.trans
        (congrArg (fun k ↦ k ≫ cokernel.π (C := X.Modules) T.ι)
          (submoduleMapOfComap_comp_ι f S T h).symm)).trans
      (((Category.assoc (obj := X.Modules) (submoduleMapOfComap f S T h)
            (T.ι : (T.toSheafOfModules : X.Modules) ⟶ N)
            (cokernel.π (C := X.Modules) T.ι)).trans
          (congrArg (fun k ↦ submoduleMapOfComap f S T h ≫ k)
            (cokernel.condition (C := X.Modules) T.ι))).trans comp_zero))

/-- The induced map on quotients commutes with the quotient projections. -/
@[reassoc]
public theorem quotientMapOfComap_π {M N : X.Modules} {S : M.Submodule} {T : N.Submodule}
    (f : M ⟶ N) (h : S ≤ AlgebraicGeometry.sheafSubmoduleComap f T) :
    cokernel.π (C := X.Modules) S.ι ≫ quotientMapOfComap f h =
      f ≫ cokernel.π (C := X.Modules) T.ι :=
  cokernel.π_desc _ _ _

/-- The map `M / 𝒥 ⁿ M ⟶ N / ℐ ᵐ N` induced by a morphism `f : M ⟶ N` of sheaves of modules,
available whenever `𝒥 ⁿ ⊆ ℐ ᵐ`. -/
public def idealPowerQuotientMap (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) :
    idealPowerQuotient J n M ⟶ idealPowerQuotient I m N :=
  quotientMapOfComap f (idealPowerMultiple_le_sheafSubmoduleComap_of_pow_le h f)

/-- `idealPowerQuotientMap` commutes with the quotient projections. -/
@[reassoc]
public theorem idealPowerQuotientMap_π (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) :
    cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι ≫
        idealPowerQuotientMap J I n m h f =
      f ≫ cokernel.π (C := X.Modules) (idealPowerMultiple I m N).ι :=
  quotientMapOfComap_π f _

/-- A surjection of sheaves of modules induces a surjection of ideal-power quotients. -/
public instance epi_idealPowerQuotientMap (J I : X.IdealSheafData) (n m : ℕ) (h : J ^ n ≤ I ^ m)
    {M N : X.Modules} (f : M ⟶ N) [Epi f] :
    Epi (idealPowerQuotientMap J I n m h f) := by
  have hcomp : Epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι ≫
      idealPowerQuotientMap J I n m h f) := by
    rw [idealPowerQuotientMap_π]
    infer_instance
  exact epi_of_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι) _

/-- `idealPowerQuotientMap` sends the identity to the identity. -/
@[simp]
public theorem idealPowerQuotientMap_id (J : X.IdealSheafData) (n : ℕ) (M : X.Modules) :
    idealPowerQuotientMap J J n n le_rfl (𝟙 M) = 𝟙 _ := by
  refine (cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι)).1 ?_
  rw [idealPowerQuotientMap_π]
  simp

/-- `idealPowerQuotientMap` is compatible with composition. -/
public theorem idealPowerQuotientMap_comp (J : X.IdealSheafData) (n : ℕ)
    {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    idealPowerQuotientMap J J n n le_rfl (f ≫ g) =
      idealPowerQuotientMap J J n n le_rfl f ≫ idealPowerQuotientMap J J n n le_rfl g := by
  refine (cancel_epi (cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι)).1 ?_
  rw [idealPowerQuotientMap_π, idealPowerQuotientMap_π_assoc, idealPowerQuotientMap_π,
    Category.assoc]

/-- Lowering the exponent: the map `M / 𝒥 ᵐ M ⟶ M / 𝒥 ⁿ M` for `n ≤ m`.

This is `idealPowerQuotientMap` on the identity of `M`, rather than
`DCAG.Algebraization.quotientMapOfLE`, so that `idealPowerQuotientMap_π` and the functoriality
lemmas above apply to it. -/
public def idealPowerQuotientDrop (J : X.IdealSheafData) {m n : ℕ} (h : n ≤ m) (M : X.Modules) :
    idealPowerQuotient J m M ⟶ idealPowerQuotient J n M :=
  idealPowerQuotientMap J J m n (Scheme.IdealSheafData.pow_le_pow_of_le J h) (𝟙 M)

/-- Lowering the exponent takes the one quotient projection to the other. -/
@[reassoc]
public theorem idealPowerQuotientDrop_π (J : X.IdealSheafData) {m n : ℕ} (h : n ≤ m)
    (M : X.Modules) :
    cokernel.π (C := X.Modules) (idealPowerMultiple J m M).ι ≫ idealPowerQuotientDrop J h M =
      cokernel.π (C := X.Modules) (idealPowerMultiple J n M).ι := by
  rw [idealPowerQuotientDrop, idealPowerQuotientMap_π]
  simp

/-- `idealPowerQuotientMap` sends an isomorphism to an isomorphism. -/
public instance isIso_idealPowerQuotientMap (J : X.IdealSheafData) (n : ℕ)
    {M N : X.Modules} (e : M ≅ N) :
    IsIso (idealPowerQuotientMap J J n n le_rfl e.hom) :=
  ⟨idealPowerQuotientMap J J n n le_rfl e.inv, by
    rw [← idealPowerQuotientMap_comp, e.hom_inv_id, idealPowerQuotientMap_id], by
    rw [← idealPowerQuotientMap_comp, e.inv_hom_id, idealPowerQuotientMap_id]⟩

/-! ### Coherence of the quotients -/

/-- The ideal-power quotient of a quasi-coherent sheaf of modules is quasi-coherent. -/
public instance isQuasicoherent_idealPowerQuotient (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] : (idealPowerQuotient I n M).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.QuasicoherentColimits.isQuasicoherent_cokernel
    (idealPowerMultiple I n M).ι

/-- The ideal-power quotient of a coherent sheaf of modules on a locally Noetherian scheme is
coherent. -/
public instance isCoherent_idealPowerQuotient [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (n : ℕ) (M : X.Modules) [M.IsCoherent] : (idealPowerQuotient I n M).IsCoherent := by
  have : M.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  exact DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_epi
    (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι)

/-! ### When the comparison map is an isomorphism -/

/-- A submodule is contained in the sectionwise kernel of the projection onto the quotient by
it. -/
public theorem submodule_le_kernelSubmodule_cokernel_π {M : X.Modules} (S : M.Submodule) :
    S ≤ kernelSubmodule (cokernel.π (C := X.Modules) S.ι) := by
  refine SheafOfModules.Submodule.le_iff.mpr fun U x hx ↦ ?_
  have key : ((cokernel.π (C := X.Modules) S.ι).val.app U).hom
      (((S.ι : (S.toSheafOfModules : X.Modules) ⟶ M).val.app U).hom ⟨x, hx⟩) = 0 :=
    congrArg (fun t : (S.toSheafOfModules : X.Modules) ⟶ cokernel (C := X.Modules) S.ι ↦
      (t.val.app U).hom ⟨x, hx⟩) (cokernel.condition (C := X.Modules) S.ι)
  have hz : ((cokernel.π (C := X.Modules) S.ι).val.app U).hom x = 0 := key
  change ((cokernel.π (C := X.Modules) S.ι).val.app U).hom x ∈
    (⊥ : (cokernel (C := X.Modules) S.ι).Submodule).toSubmodule.obj U
  rw [hz]
  exact Submodule.zero_mem _

/-- The sections of `M / ℐ ⁿ M` over an affine open `U` are annihilated by `ℐ(U) ⁿ`. -/
public theorem pow_smul_top_idealPowerQuotient_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] (U : X.affineOpens) :
    I.ideal U ^ n • (⊤ : Submodule Γ(X, U.1) Γ(idealPowerQuotient I n M, U.1)) = ⊥ := by
  refine le_antisymm (Submodule.smul_le.2 fun a ha x _ ↦ ?_) bot_le
  obtain ⟨y, hy⟩ : ∃ y, (cokernel.π (C := X.Modules)
      (idealPowerMultiple I n M).ι).app U.1 y = x :=
    DCAG.SectionEpiAffine.surjective_app_of_isAffineOpen X
      (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι) U.1 U.2 x
  have hmem : a • y ∈ (idealPowerMultiple I n M).toSubmodule.obj (op U.1) :=
    (idealPowerMultiple_le_iff I n M _).1 le_rfl U
      (Submodule.smul_mem_smul ha (Submodule.mem_top (x := y)))
  have hker := SheafOfModules.Submodule.le_iff.mp
    (submodule_le_kernelSubmodule_cokernel_π (idealPowerMultiple I n M)) (op U.1) hmem
  rw [kernelSubmodule_toSubmodule_obj] at hker
  refine (Submodule.mem_bot _).2 ?_
  calc a • x
      = a • (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι).app U.1 y := by rw [hy]
    _ = (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι).app U.1 (a • y) :=
        (Scheme.Modules.Hom.app_smul _ a y).symm
    _ = 0 := hker

/-- The `ℐ ⁿ`-multiple of the `ℐ ⁿ`-quotient vanishes. -/
public theorem idealPowerMultiple_idealPowerQuotient_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] :
    idealPowerMultiple I n (idealPowerQuotient I n M) = ⊥ := by
  refine le_antisymm ((idealPowerMultiple_le_iff I n _ ⊥).2 fun U ↦ ?_) bot_le
  rw [pow_smul_top_idealPowerQuotient_eq_bot I n M U]
  exact bot_le

/-- The projection onto the quotient by the zero submodule is an isomorphism. -/
public theorem isIso_cokernel_π_of_eq_bot {M : X.Modules} (S : M.Submodule) (h : S = ⊥) :
    IsIso (cokernel.π (C := X.Modules) S.ι) := by
  subst h
  exact cokernel.π_of_zero ((Category.id_comp _).symm.trans (comp_sheafBot_ι_eq_zero (𝟙 _)))

/-- If `ℐ ⁿ M` vanishes then `M` is already its own `ℐ ⁿ`-quotient. -/
public theorem isIso_cokernel_π_of_idealPowerMultiple_eq_bot (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) (hbot : idealPowerMultiple I n M = ⊥) :
    IsIso (cokernel.π (C := X.Modules) (idealPowerMultiple I n M).ι) :=
  isIso_cokernel_π_of_eq_bot _ hbot

/-- Dividing the `ℐ ⁿ`-quotient by `ℐ ⁿ` a second time changes nothing. -/
public instance isIso_cokernel_π_idealPowerQuotient (I : X.IdealSheafData) (n : ℕ)
    (M : X.Modules) [M.IsQuasicoherent] :
    IsIso (cokernel.π (C := X.Modules)
      (idealPowerMultiple I n (idealPowerQuotient I n M)).ι) :=
  isIso_cokernel_π_of_idealPowerMultiple_eq_bot I n _
    (idealPowerMultiple_idealPowerQuotient_eq_bot I n M)

/-! ### Two isomorphisms out of a common object

Two invertible maps `α : B ⟶ D` and `β : B ⟶ E` out of a common object give an isomorphism
`D ≅ E`, which carries a factorization through `α` to the corresponding factorization through
`β`. -/

end DCAG.Algebraization

end
