/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleRankOne/SiteConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Defs
public import Preliminaries.ModulesOnSites.Sheaf.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify

/-!
# Invertible sheaves of modules on a locally ringed site

Let `L` be an invertible sheaf of modules on a locally ringed site.

## Main results

* `DCAG.SheafOfModules.exists_cover_over_iso_unit`: `L` is isomorphic to the structure sheaf on a
  covering of every object.
* `AlgebraicGeometry.RingedSite.isFiniteLocallyFreeOfRank_one_of_isInvertible'`: `L` is finite
  locally free of rank one.

## References

* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N) — an invertible module is
  locally a direct summand of a finite free module.
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K) — invertibility from a
  trivializing pairing.
* [Stacks Project, Tag 04ES](https://stacks.math.columbia.edu/tag/04ES) — the local-unit conditions.
* [Stacks Project, Tag 04EU](https://stacks.math.columbia.edu/tag/04EU) — locally ringed sites.
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409) — finite locally free
  modules of a fixed rank on a ringed site.
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace AlgebraicGeometry.RingedSite

/-! ### Finitely many sections summing to one -/

section UnitIdeal

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- If the sum of finitely many sections is a unit, then locally one of them is. -/
private theorem locallyOnCovering_exists_isUnit_of_isUnit_sum {O : Sheaf J CommRingCat.{w}}
    (hO : LocallyEitherUnit O) (n : ℕ) :
    ∀ (U : C) (a : Fin (n + 1) → O.obj.obj (op U)), IsUnit (∑ i, a i) →
      DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering J U
        (fun {_} g ↦ ∃ i, IsUnit (O.obj.map g.op (a i))) := by
  induction n with
  | zero =>
    exact fun U a ha ↦ ⟨⊤, J.top_mem U, fun V g _ ↦ ⟨0, by simpa using ha.map (O.obj.map g.op).hom⟩⟩
  | succ n ih =>
    rintro U a ⟨c, hc⟩
    obtain ⟨S, hS, hSP⟩ := hO U (↑c⁻¹ * a 0)
    refine DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering.refine _ S hS fun V g hg ↦ ?_
    rcases hSP g hg with hu | hu
    · refine ⟨⊤, J.top_mem V, fun W g' _ ↦ ⟨0, ?_⟩⟩
      rw [map_mul] at hu
      simpa using (isUnit_of_mul_isUnit_right hu).map (O.obj.map g'.op).hom
    · have hsum : 1 - ↑c⁻¹ * a 0 = ↑c⁻¹ * ∑ i : Fin (n + 1), a i.succ := by
        rw [← c.inv_mul, hc, Fin.sum_univ_succ]
        ring
      rw [hsum, map_mul, map_sum] at hu
      refine (ih V _ (isUnit_of_mul_isUnit_right hu)).mono ?_
      rintro W g' ⟨i, hi⟩
      exact ⟨i.succ, by simpa using hi⟩

/-- Locally, one of finitely many sections summing to `1` is a unit. -/
theorem locallyOnCovering_exists_isUnit_of_sum_eq_one {O : Sheaf J CommRingCat.{w}}
    (hO : LocallyEitherUnit O) (n : ℕ) (U : C) (a : Fin (n + 1) → O.obj.obj (op U))
    (ha : ∑ i, a i = 1) :
    DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering J U
      (fun {_} g ↦ ∃ i, IsUnit (O.obj.map g.op (a i))) :=
  locallyOnCovering_exists_isUnit_of_isUnit_sum hO n U a (ha ▸ isUnit_one)

end UnitIdeal

end AlgebraicGeometry.RingedSite

namespace DCAG.SheafOfModules

/-! ### A generating section trivializes the module -/

section Generator

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A section by which multiplication is bijective trivializes the module. -/
noncomputable def overIsoUnitOfBijectiveSmul (L : SheafOfModules.{w} R) (U : C)
    (s : L.val.obj (op U))
    (hs : ∀ (V : C) (f : V ⟶ U),
      Function.Bijective (fun r : R.obj.obj (op V) ↦ r • L.val.map f.op s)) :
    L.over U ≅ SheafOfModules.unit (R.over U) := by
  let sec : (L.over U).val.sections :=
    PresheafOfModules.sectionsMk (fun W ↦ L.val.map W.unop.hom.op s) (by
      intro W W' f
      change L.val.map f.unop.left.op (L.val.map W.unop.hom.op s) = _
      rw [← L.val.map_comp_apply]
      change L.val.map (f.unop.left ≫ W.unop.hom).op s = _
      rw [f.unop.w])
  let φ : SheafOfModules.unit (R.over U) ⟶ L.over U :=
    ⟨(L.over U).val.unitHomEquiv.symm sec⟩
  have hφ (W : (Over U)ᵒᵖ) : IsIso (φ.val.app W) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hs W.unop.left W.unop.hom)
  have ψ : (SheafOfModules.unit (R.over U)).val ≅ (L.over U).val :=
    PresheafOfModules.isoMk (fun W ↦ @asIso _ _ _ _ (φ.val.app W) (hφ W))
      (fun _ _ f ↦ φ.val.naturality f)
  exact ((SheafOfModules.fullyFaithfulForget (R.over U)).preimageIso
    (X := SheafOfModules.unit (R.over U)) (Y := L.over U) ψ).symm

end Generator

/-! ### Pure tensors pairing to a unit -/

section Pairing

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {Lp Np : PresheafOfModules.{w} (ringPresheaf O)}

/-- A pairing `Lp ⊗ Np ⟶ 𝒪` of presheaves of modules, read over a single object as an
`𝒪(U)`-linear map out of the tensor product of the modules of sections. -/
noncomputable abbrev pairingMap
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    (U : C) :
    TensorProduct (O.obj (op U)) (Lp.obj (op U)) (Np.obj (op U)) →ₗ[O.obj (op U)]
      O.obj (op U) :=
  (ψ.app (op U)).hom

/-- A pairing commutes with restriction: it is a morphism of presheaves of modules, and the
restriction of a pure tensor is the pure tensor of the restrictions. -/
theorem pairingMap_map
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    {U V : C} (f : V ⟶ U) (s : Lp.obj (op U)) (t : Np.obj (op U)) :
    pairingMap ψ V (Lp.map f.op s ⊗ₜ Np.map f.op t) =
      O.map f.op (pairingMap ψ U (s ⊗ₜ t)) :=
  PresheafOfModules.naturality_apply ψ f.op (s ⊗ₜ t)

/-- Scalars pull out of the first factor of a pure tensor under a pairing. -/
private theorem pairingMap_smul_tmul
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    (U : C) (r : O.obj (op U)) (s : Lp.obj (op U)) (t : Np.obj (op U)) :
    pairingMap ψ U ((r • s) ⊗ₜ t) = r * pairingMap ψ U (s ⊗ₜ t) := by
  rw [← TensorProduct.smul_tmul', map_smul, smul_eq_mul]

/-- A pure tensor pairing to `1` makes tensoring by its second factor injective. Contracting `x ⊗ t`
against `s` through the pairing recovers `x`, because `B (s ⊗ t) = 1`. -/
private theorem injective_tmul_of_pairing_eq_one {Rg M N : Type*} [CommRing Rg]
    [AddCommGroup M] [Module Rg M] [AddCommGroup N] [Module Rg N]
    (B : TensorProduct Rg M N →ₗ[Rg] Rg) (s : M) (t : N) (h : B (s ⊗ₜ t) = 1) :
    Function.Injective (fun x : M ↦ x ⊗ₜ[Rg] t) := by
  let c := (TensorProduct.rid Rg M).toLinearMap.comp
    (TensorProduct.map LinearMap.id (B.comp (TensorProduct.mk Rg M N s)))
  intro x y hxy
  simpa [c, h] using congrArg c hxy

/-- A pure tensor pairing to the unit section makes its first factor a basis. -/
theorem bijective_smul_of_pairing_eq_one (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ]
    (U : C) (s : Lp.obj (op U)) (t : Np.obj (op U))
    (hst : pairingMap ψ U (s ⊗ₜ t) = 1) :
    Function.Bijective (fun r : O.obj (op U) ↦ r • s) := by
  refine ⟨fun r q hrq ↦ ?_, fun x ↦ ⟨pairingMap ψ U (x ⊗ₜ t), ?_⟩⟩
  · simpa only [pairingMap_smul_tmul, hst, mul_one] using
      congrArg (fun x ↦ pairingMap ψ U (x ⊗ₜ t)) hrq
  · set y := pairingMap ψ U (x ⊗ₜ t) • s
    set ψ' := (PresheafOfModules.toPresheaf
      (ringPresheaf O)).map ψ
    have he : ψ'.app (op U) (y ⊗ₜ t) = ψ'.app (op U) (x ⊗ₜ t) := by
      change pairingMap ψ U ((pairingMap ψ U (x ⊗ₜ t) • s) ⊗ₜ t) = pairingMap ψ U (x ⊗ₜ t)
      rw [pairingMap_smul_tmul, hst, mul_one]
    have hS : Presheaf.equalizerSieve (F := (Lp ⊗ Np).presheaf) (y ⊗ₜ t) (x ⊗ₜ t) ∈ J U :=
      Presheaf.equalizerSieve_mem J ψ' _ _ he
    have hsep := Presheaf.isSheaf_comp_of_isSheaf J Lp.presheaf (forget AddCommGrpCat) hLp
    refine (hsep.isSheafFor _ hS).isSeparatedFor.ext fun V f hf ↦ ?_
    have hst' : pairingMap ψ V (Lp.map f.op s ⊗ₜ Np.map f.op t) = 1 := by
      rw [pairingMap_map, hst, map_one]
    exact injective_tmul_of_pairing_eq_one (pairingMap ψ V)
      (Lp.map f.op s) (Np.map f.op t) hst' hf

/-- A pure tensor pairing to a unit produces a generating section over the whole slice site. -/
theorem exists_bijective_smul_of_isUnit_pairing (hLp : Presheaf.IsSheaf J Lp.presheaf)
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w} (ringPresheaf O)))
    [PresheafOfModules.IsLocallyInjective J ψ]
    (U : C) (s : Lp.obj (op U)) (t : Np.obj (op U))
    (hst : IsUnit (pairingMap ψ U (s ⊗ₜ t))) :
    ∃ e : Lp.obj (op U), ∀ (V : C) (f : V ⟶ U),
      Function.Bijective (fun r : O.obj (op V) ↦ r • Lp.map f.op e) := by
  obtain ⟨a, ha⟩ := hst
  refine ⟨((a⁻¹ : (O.obj (op U))ˣ) : O.obj (op U)) • s, fun V f ↦ ?_⟩
  have hs' : pairingMap ψ U ((((a⁻¹ : (O.obj (op U))ˣ) : O.obj (op U)) • s) ⊗ₜ t) = 1 := by
    rw [pairingMap_smul_tmul, ← ha, Units.inv_mul]
  refine bijective_smul_of_pairing_eq_one hLp ψ V _ (Np.map f.op t) ?_
  rw [pairingMap_map, hs', map_one]

end Pairing

/-! ### Locally free sheaves of rank one are invertible -/

section Main

open AlgebraicGeometry

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (Osh : Sheaf J CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf Osh.obj))
  (L : SheafOfModules.{w} (TensorSheafification.structureSheaf Osh.obj hO))

/-- An invertible module on a site with the local-unit condition is locally trivial over every
object. -/
theorem locallyOnCovering_nonempty_over_iso_unit
    (hOloc : RingedSite.LocallyEitherUnit Osh) [IsInvertible Osh.obj hO L] (U : C) :
    DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering J U
      (fun {V} _ ↦ Nonempty (L.over V ≅ SheafOfModules.unit
        ((TensorSheafification.structureSheaf Osh.obj hO).over V))) := by
  classical
  obtain ⟨Np, ψ, hsurj, hinj⟩ :=
    exists_locallyBijective_pairing L.isSheaf ‹IsInvertible Osh.obj hO L›
  have := hsurj
  have := hinj
  refine DCAG.Sheaves.LocallyRingedSite.LocallyOnCovering.refine _
    (Presheaf.imageSieve ((PresheafOfModules.toPresheaf
      (ringPresheaf Osh.obj)).map ψ) (1 : Osh.obj.obj (op U)))
    (Presheaf.imageSieve_mem J _ _) ?_
  rintro V g ⟨z, hz⟩
  have hz1 : pairingMap ψ V z = 1 := by
    change pairingMap ψ V z = (Osh.obj.map g.op).hom 1 at hz
    simpa only [map_one] using hz
  obtain ⟨n, x, y, hxy⟩ := exists_fin_tmul_eq z
  have pad : ∀ {M : Type w} [Zero M] (x : Fin n → M), ∃ x' : Fin (n + 1) → M,
      (∀ j : Fin n, x' j.castSucc = x j) ∧ x' (Fin.last n) = 0 :=
    fun x ↦ ⟨Fin.snoc x 0, fun j ↦ Fin.snoc_castSucc _ _ _, Fin.snoc_last _ _⟩
  obtain ⟨x', hx'c, hx'l⟩ := pad x
  obtain ⟨y', hy'c, hy'l⟩ := pad y
  have hasum : ∑ j, pairingMap ψ V (x' j ⊗ₜ y' j) = 1 := by
    rw [Fin.sum_univ_castSucc, hx'l, hy'l, TensorProduct.zero_tmul, map_zero, add_zero]
    simp only [hx'c, hy'c]
    rw [← map_sum]
    exact (congrArg (fun t ↦ pairingMap ψ V t) hxy).trans hz1
  refine (RingedSite.locallyOnCovering_exists_isUnit_of_sum_eq_one hOloc n V _ hasum).mono ?_
  rintro W g' ⟨j, hj⟩
  rw [← pairingMap_map ψ g'] at hj
  obtain ⟨e, he⟩ := exists_bijective_smul_of_isUnit_pairing L.isSheaf ψ W _ _ hj
  exact ⟨overIsoUnitOfBijectiveSmul L W e he⟩

/-- Let one of two functions with sum `1` be locally invertible. Then an invertible sheaf of modules
is isomorphic to the structure sheaf on a covering of every object. -/
theorem exists_cover_over_iso_unit
    (hOloc : RingedSite.LocallyEitherUnit Osh) [IsInvertible Osh.obj hO L] (U : C) :
    ∃ (I : Type (max u v)) (V : I → C) (f : ∀ i, V i ⟶ U),
      Sieve.ofArrows V f ∈ J U ∧
        ∀ i, Nonempty (L.over (V i) ≅ SheafOfModules.unit
          ((TensorSheafification.structureSheaf Osh.obj hO).over (V i))) := by
  obtain ⟨S, hS, hSP⟩ := locallyOnCovering_nonempty_over_iso_unit Osh hO L hOloc U
  obtain ⟨I, V, f, hVf⟩ := S.exists_eq_ofArrows
  refine ⟨I, V, f, hVf ▸ hS, fun i ↦ hSP (f i) ?_⟩
  rw [hVf]
  exact ⟨V i, 𝟙 _, f i, Presieve.ofArrows.mk i, Category.id_comp _⟩

/-- An invertible module on a site with the local-unit condition is locally trivial. -/
theorem Invertible.isLocallyTrivial_of_locallyEitherUnit
    (hOloc : RingedSite.LocallyEitherUnit Osh) [IsInvertible Osh.obj hO L] :
    Invertible.IsLocallyTrivial L := by
  refine ⟨{W : C // Nonempty (L.over W ≅ SheafOfModules.unit
      ((TensorSheafification.structureSheaf Osh.obj hO).over W))}, Subtype.val, ?_, fun i ↦ i.2⟩
  intro W
  obtain ⟨I, V, f, hcov, hiso⟩ := exists_cover_over_iso_unit Osh hO L hOloc W
  refine J.superset_covering ((Sieve.ofArrows_le_ofObjects V f).trans
    (Sieve.ofObjects_mono ?_)) hcov
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨V i, hiso i⟩, rfl⟩

section Slice

variable [∀ A : C, HasWeakSheafify (J.over A) AddCommGrpCat.{w}]
  [∀ A : C, (J.over A).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Let one of two functions with sum `1` be locally invertible. Then an invertible sheaf of modules
is finite locally free of rank one. -/
theorem Invertible.isFiniteLocallyFreeOfRank_one_of_locallyEitherUnit
    (hOloc : RingedSite.LocallyEitherUnit Osh) [IsInvertible Osh.obj hO L] :
    Invertible.IsFiniteLocallyFreeOfRank L 1 :=
  have := Invertible.isLocallyTrivial_of_locallyEitherUnit Osh hO L hOloc
  Invertible.isFiniteLocallyFreeOfRank_one_of_isLocallyTrivial L

end Slice

end Main

end DCAG.SheafOfModules

namespace AlgebraicGeometry.RingedSite

/-! ### The converse clause for a locally ringed site -/

/-- An invertible sheaf of modules on a locally ringed site is finite locally free of rank one. -/
theorem isFiniteLocallyFreeOfRank_one_of_isInvertible' (X : RingedSite.{u, v, w})
    [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (L : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (hX : IsLocallyRinged X)
    [DCAG.SheafOfModules.IsInvertible X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property L] :
    IsFiniteLocallyFreeOfRank X L 1 := by
  intro U
  obtain ⟨I, V, f, hcov, hiso⟩ :=
    DCAG.SheafOfModules.exists_cover_over_iso_unit X.O
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property L hX.2 U
  refine ⟨I, V, f, hcov, fun i ↦ ?_⟩
  obtain ⟨e⟩ : Nonempty (L.over (V i) ≅
      SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf X.O).over (V i))) := hiso i
  refine ⟨fun _ ↦ e.inv, ⟨Limits.Cofan.IsColimit.mk _ (fun s ↦ e.hom ≫ s.inj 0) ?_ ?_⟩⟩
  · intro s j
    fin_cases j
    change e.inv ≫ e.hom ≫ s.inj 0 = s.inj 0
    rw [Iso.inv_hom_id_assoc]
  · intro s m hm
    have h0 : e.inv ≫ m = s.inj 0 := hm 0
    rw [← h0, Iso.hom_inv_id_assoc]

end AlgebraicGeometry.RingedSite

end
