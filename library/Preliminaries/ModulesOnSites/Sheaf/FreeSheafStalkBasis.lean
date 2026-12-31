/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeSheafStalkBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafSections
public import Preliminaries.CommutativeAlgebra.ExteriorAlgebra.Prod
public import Preliminaries.ModulesOnSites.Sheaf.KoszulExteriorBasis
public import Preliminaries.Tags.StacksAttribute

/-!
# Stalks of finite free sheaves of modules and of their exterior powers

## References

* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open SheafOfModules.GradedAlgebra (ringSheafOfIsSheaf)

universe u

namespace DCAG.SheafOfModules

section StalkBasis

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
  (M : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat))

/-- The germ of a section, as an additive map. -/
noncomputable def germAddHom {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) :
    ↑(M.obj (op U)) →+ ↑(TopCat.Presheaf.stalk M.presheaf x) where
  toFun s := TopCat.Presheaf.germ M.presheaf U x hx s
  map_zero' := map_zero _
  map_add' a c := map_add _ a c

/-- The restriction of a section, as an additive map. -/
noncomputable def resAddHom {U V : Opens ↥X} (h : V ≤ U) :
    ↑(M.obj (op U)) →+ ↑(M.obj (op V)) where
  toFun s := M.map (homOfLE h).op s
  map_zero' := map_zero _
  map_add' a c := map_add _ a c

/-- `germAddHom M U hx` takes a section to its germ. -/
theorem germAddHom_apply {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (s : ↑(M.obj (op U))) :
    germAddHom M U hx s = TopCat.Presheaf.germ M.presheaf U x hx s := rfl

/-- `resAddHom M h` takes a section to its restriction. -/
theorem resAddHom_apply {U V : Opens ↥X} (h : V ≤ U) (s : ↑(M.obj (op U))) :
    resAddHom M h s = M.map (homOfLE h).op s := rfl

/-- The germ of `a • s` is the germ of `a` times that of `s`. -/
theorem germAddHom_smul {x : ↥X} (U : Opens ↥X) (hx : x ∈ U)
    (a : ↑((R ⋙ forget₂ CommRingCat RingCat).obj (op U))) (s : ↑(M.obj (op U))) :
    germAddHom M U hx (a • s) = R.germ U x hx a • germAddHom M U hx s :=
  PresheafOfModules.germ_smul M x U hx a s

/-- The restriction of `a • s` is the restriction of `a` times that of `s`. -/
theorem resAddHom_smul {U V : Opens ↥X} (h : V ≤ U)
    (a : ↑((R ⋙ forget₂ CommRingCat RingCat).obj (op U))) (s : ↑(M.obj (op U))) :
    resAddHom M h (a • s) = (R ⋙ forget₂ CommRingCat RingCat).map (homOfLE h).op a •
      resAddHom M h s :=
  PresheafOfModules.map_smul M (homOfLE h).op a s

/-- The germ of a restriction is the germ of the section. -/
theorem germAddHom_resAddHom {x : ↥X} {U V : Opens ↥X} (h : V ≤ U) (hx : x ∈ V)
    (s : ↑(M.obj (op U))) :
    germAddHom M V hx (resAddHom M h s) = germAddHom M U (h hx) s :=
  TopCat.Presheaf.germ_res_apply M.presheaf (homOfLE h) x hx s

variable {κ : Type u} [Fintype κ]
  (β : ∀ U : Opens ↥X, Module.Basis κ ↑((R ⋙ forget₂ CommRingCat RingCat).obj (op U))
    ↑(M.obj (op U)))

/-- The linear map from `O_x^κ` to the stalk of `M` of bases of the sections. -/
noncomputable def toStalkOfBasis (x : ↥X) :
    (κ → ↑(TopCat.Presheaf.stalk R x)) →ₗ[↑(TopCat.Presheaf.stalk R x)]
      ↑(TopCat.Presheaf.stalk M.presheaf x) :=
  ∑ k : κ, (LinearMap.toSpanSingleton ↑(TopCat.Presheaf.stalk R x) _
    (germAddHom M (⊤ : Opens ↥X) (Set.mem_univ x) (β ⊤ k))).comp (LinearMap.proj k)

/-- `toStalkOfBasis M β x v` is the sum of the `v k` times the germs of the basis. -/
theorem toStalkOfBasis_apply (x : ↥X) (v : κ → ↑(TopCat.Presheaf.stalk R x)) :
    toStalkOfBasis M β x v =
      ∑ k : κ, v k • germAddHom M (⊤ : Opens ↥X) (Set.mem_univ x) (β ⊤ k) := by
  rw [toStalkOfBasis, LinearMap.sum_apply]
  rfl

variable (hβ : ∀ {U V : Opens ↥X} (h : V ≤ U) (k : κ), resAddHom M h (β U k) = β V k)

include hβ

omit [Fintype κ] in
/-- The germ of a basis section does not depend on the open set. -/
theorem germAddHom_basis {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (k : κ) :
    germAddHom M U hx (β U k) = germAddHom M (⊤ : Opens ↥X) (Set.mem_univ x) (β ⊤ k) := by
  rw [← hβ (le_top : U ≤ ⊤) k, germAddHom_resAddHom]

/-- `toStalkOfBasis` takes the germs of the coordinates of `s` to the germ of `s`. -/
theorem toStalkOfBasis_germ {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (s : ↑(M.obj (op U))) :
    toStalkOfBasis M β x (fun k ↦ R.germ U x hx ((β U).repr s k)) = germAddHom M U hx s := by
  rw [toStalkOfBasis_apply]
  conv_rhs => rw [← (β U).sum_repr s]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [germAddHom_smul, germAddHom_basis M β hβ U hx k]

/-- `toStalkOfBasis` is surjective. -/
theorem toStalkOfBasis_surjective (x : ↥X) : Function.Surjective (toStalkOfBasis M β x) := by
  intro m
  obtain ⟨U, hx, s, hs⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  exact ⟨_, (toStalkOfBasis_germ M β hβ U hx s).trans hs⟩

/-- A linear relation between the basis sections over `V` restricts to one over `W ⊆ V`. -/
private theorem sum_map_smul_eq_zero_of_sum_smul_eq_zero {V W : Opens ↥X} (h : W ≤ V)
    (c : κ → ↑((R ⋙ forget₂ CommRingCat RingCat).obj (op V)))
    (hc : resAddHom M h (∑ k : κ, c k • β V k) = 0) :
    ∑ k : κ, (R ⋙ forget₂ CommRingCat RingCat).map (homOfLE h).op (c k) • β W k = 0 := by
  refine Eq.trans (Eq.symm (Eq.trans (map_sum (resAddHom M h) _ _)
    (Finset.sum_congr rfl fun k _ ↦ ?_))) hc
  exact (resAddHom_smul M h (c k) (β V k)).trans (congrArg _ (hβ h k))

/-- `toStalkOfBasis` is injective. -/
theorem toStalkOfBasis_injective (x : ↥X) : Function.Injective (toStalkOfBasis M β x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  classical
  choose W hW a ha using fun k : κ ↦ TopCat.Presheaf.exists_germ_eq R (v k)
  have hmem : x ∈ (⨅ k, W k : Opens ↥X) := by
    simp only [← SetLike.mem_coe, Opens.coe_iInf, Set.mem_iInter]
    exact hW
  set V : Opens ↥X := ⨅ k, W k with hV
  set c : κ → ↑((R ⋙ forget₂ CommRingCat RingCat).obj (op V)) :=
    fun k ↦ R.map (homOfLE (iInf_le _ k)).op (a k) with hc
  have hcg : ∀ k : κ, R.germ V x hmem (c k) = v k := fun k ↦ by
    rw [hc]
    exact (R.germ_res_apply (homOfLE (iInf_le W k)) x hmem (a k)).trans (ha k)
  have h1 : germAddHom M V hmem (∑ k : κ, c k • β V k) =
      ∑ k : κ, v k • germAddHom M (⊤ : Opens ↥X) (Set.mem_univ x) (β ⊤ k) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [germAddHom_smul, hcg k, germAddHom_basis M β hβ V hmem k]
  have hs : germAddHom M V hmem (∑ k : κ, c k • β V k) = 0 := by
    rw [h1, ← toStalkOfBasis_apply]; exact hv
  obtain ⟨W', hxW', iW'V, _, hW'⟩ :=
    TopCat.Presheaf.germ_eq M.presheaf x hmem hmem (∑ k : κ, c k • β V k) 0
      (by rw [map_zero]; exact hs)
  have hle : W' ≤ V := leOfHom iW'V
  have hzero := sum_map_smul_eq_zero_of_sum_smul_eq_zero M β hβ hle c (by
    rw [resAddHom_apply, show (homOfLE hle : W' ⟶ V) = iW'V from Subsingleton.elim _ _]
    exact hW'.trans (map_zero _))
  have hcoef := fun k ↦ Fintype.linearIndependent_iff.1 (β W').linearIndependent
    (fun k ↦ (R ⋙ forget₂ CommRingCat RingCat).map (homOfLE hle).op (c k)) hzero k
  funext k
  rw [← hcg k, ← TopCat.Presheaf.germ_res_apply R (homOfLE hle) x hxW' (c k),
    show R.map (homOfLE hle).op (c k) = 0 from hcoef k, map_zero, Pi.zero_apply]

/-- The stalk of a presheaf of modules with compatible finite bases is free on the germs of the
basis. -/
@[ega "II 6.5.3" "partial"]
noncomputable def stalkEquivOfBasis (x : ↥X) :
    (κ → ↑(TopCat.Presheaf.stalk R x)) ≃ₗ[↑(TopCat.Presheaf.stalk R x)]
      ↑(TopCat.Presheaf.stalk M.presheaf x) :=
  LinearEquiv.ofBijective (toStalkOfBasis M β x)
    ⟨toStalkOfBasis_injective M β hβ x, toStalkOfBasis_surjective M β hβ x⟩

/-- `stalkEquivOfBasis` is `toStalkOfBasis`. -/
theorem stalkEquivOfBasis_apply (x : ↥X) (v : κ → ↑(TopCat.Presheaf.stalk R x)) :
    stalkEquivOfBasis M β hβ x v = toStalkOfBasis M β x v := rfl

/-- `stalkEquivOfBasis` takes `e_k` to the germ of the `k`-th basis section. -/
theorem stalkEquivOfBasis_single [DecidableEq κ] {x : ↥X} (U : Opens ↥X) (hx : x ∈ U)
    (k : κ) :
    stalkEquivOfBasis M β hβ x (Pi.single k 1) = germAddHom M U hx (β U k) := by
  rw [stalkEquivOfBasis_apply, toStalkOfBasis_apply, germAddHom_basis M β hβ U hx k,
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
      (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, zero_smul]),
    Pi.single_eq_same, one_smul]

end StalkBasis

/-! ### The stalk of a finite free sheaf of modules -/

section FreeStalk

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- The coordinates of the `k`-th generator of a free sheaf are `1` at `k` and zero else. -/
theorem freeSection_eval_eq_freeMk (V : (Opens ↥X)ᵒᵖ) (k : ι) :
    (_root_.SheafOfModules.freeSection
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) k).eval V =
      freeMk (S := toRingCat (Opens.grothendieckTopology ↥X) Osharp) V (Pi.single k 1) := by
  have hexp : freeMk (S := toRingCat (Opens.grothendieckTopology ↥X) Osharp) V
        (Pi.single k 1) =
      ∑ i : ι, (_root_.SheafOfModules.ιFree
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) i).val.app V
          (toUnit V ((Pi.single k 1 :
            ι → ↑((toRingCat (Opens.grothendieckTopology ↥X) Osharp).obj.obj V)) i)) := rfl
  rw [hexp, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
    (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb]; exact map_zero _), Pi.single_eq_same]
  exact freeSection_eval k V

/-- The generators of a finite free sheaf of modules, as a basis of its sections. -/
noncomputable def freeSheafBasis (U : Opens ↥X) :
    Module.Basis ι ↑((Osharp.obj ⋙ forget₂ CommRingCat RingCat).obj (op U))
      ↑((_root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) ι).val.obj (op U)) :=
  freeCoordBasis (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property (op U)

/-- The `k`-th vector of `freeSheafBasis` is the `k`-th generator. -/
theorem freeSheafBasis_apply (U : Opens ↥X) (k : ι) :
    freeSheafBasis (Osharp := Osharp) U k =
      (_root_.SheafOfModules.freeSection
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) k).eval (op U) := by
  have h1 : freeSheafBasis (Osharp := Osharp) U k =
      freeCoordBasis (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property (op U) k := rfl
  rw [h1]
  refine (freeCoord_bijective
    (S := toRingCat (Opens.grothendieckTopology ↥X) Osharp) (op U)).1 ?_
  rw [freeCoord_freeCoordBasis, freeSection_eval_eq_freeMk, freeCoord_freeMk]

/-- `freeSheafBasis` commutes with restriction. -/
theorem freeSheafBasis_natural {U V : Opens ↥X} (h : V ≤ U) (k : ι) :
    resAddHom (_root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) ι).val h
        (freeSheafBasis (Osharp := Osharp) U k) =
      freeSheafBasis V k :=
  freeCoordBasis_map (toRingCat (Opens.grothendieckTopology ↥X) Osharp).property
    (homOfLE h).op k

/-- The stalk of a finite free sheaf of modules is free on the germs of the generators. -/
noncomputable def freeStalkEquiv (x : ↥X) :
    (ι → ↑(TopCat.Presheaf.stalk Osharp.obj x)) ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ↑(TopCat.Presheaf.stalk (_root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) ι).val.presheaf x) :=
  stalkEquivOfBasis _ freeSheafBasis freeSheafBasis_natural x

/-- `freeStalkEquiv` takes `e_k` to the germ of the `k`-th generator. -/
@[ega "0 5.5.5"]
theorem freeStalkEquiv_single {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (k : ι) :
    freeStalkEquiv (Osharp := Osharp) (ι := ι) x (Pi.single k 1) =
      TopCat.Presheaf.germ (_root_.SheafOfModules.free
        (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) ι).val.presheaf U x hx
        ((_root_.SheafOfModules.freeSection
          (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) k).eval (op U)) :=
  (stalkEquivOfBasis_single _ freeSheafBasis freeSheafBasis_natural U hx k).trans
    (congrArg (germAddHom _ U hx) (freeSheafBasis_apply (Osharp := Osharp) U k))

/-- The inverse of `freeStalkEquiv` takes the germ of the `k`-th generator to `e_k`. -/
theorem freeStalkEquiv_symm_germ_freeSection {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (k : ι) :
    (freeStalkEquiv (Osharp := Osharp) (ι := ι) x).symm
        (TopCat.Presheaf.germ (_root_.SheafOfModules.free
          (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) ι).val.presheaf U x hx
          ((_root_.SheafOfModules.freeSection
            (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp) k).eval (op U))) =
      Pi.single k 1 :=
  (LinearEquiv.symm_apply_eq _).2 (freeStalkEquiv_single U hx k).symm

end FreeStalk

/-! ### The stalk of an exterior power of a finite free sheaf of modules, in coordinates -/

section ExteriorFree

open DCAG.RegularSequence

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}

/-- The stalk of `O^r` is `O_x^r`. -/
noncomputable def koszulFreeStalkEquiv (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (koszulFreeSheaf Osharp r).val.presheaf x)
      ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)) :=
  (freeStalkEquiv (Osharp := Osharp) (ι := ULift.{u} (Fin r)) x).symm ≪≫ₗ
    LinearEquiv.funCongrLeft ↑(TopCat.Presheaf.stalk Osharp.obj x)
      ↑(TopCat.Presheaf.stalk Osharp.obj x) (Equiv.ulift (α := Fin r)).symm

/-- `koszulFreeStalkEquiv` takes the germ of the `k`-th generator to `e_k`. -/
theorem koszulFreeStalkEquiv_germ_freeSection {x : ↥X} (U : Opens ↥X) (hx : x ∈ U) (k : Fin r) :
    koszulFreeStalkEquiv (Osharp := Osharp) (r := r) x
        (TopCat.Presheaf.germ (koszulFreeSheaf Osharp r).val.presheaf U x hx
          ((_root_.SheafOfModules.freeSection
            (R := toRingCat (Opens.grothendieckTopology ↥X) Osharp)
            (ULift.up k)).eval (op U))) =
      Pi.single k 1 := by
  rw [koszulFreeStalkEquiv, LinearEquiv.trans_apply,
    freeStalkEquiv_symm_germ_freeSection U hx (ULift.up k), LinearEquiv.funCongrLeft_apply]
  funext j
  by_cases h : j = k
  · subst h
    rw [Pi.single_eq_same]
    exact Pi.single_eq_same _ _
  · rw [Pi.single_eq_of_ne h]
    exact Pi.single_eq_of_ne (fun hj ↦ h (ULift.up_injective hj)) _

variable (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
  (Opens.grothendieckTopology ↥X) (koszulFreeSheaf Osharp r))

/-- The stalk of `⋀^n O^r` is `⋀^n O_x^r`. -/
noncomputable def exteriorKoszulStalkEquiv (n : ℕ) (x : ↥X) :
    ↑(TopCat.Presheaf.stalk (A.exteriorPower n).val.presheaf x)
      ≃ₗ[↑(TopCat.Presheaf.stalk Osharp.obj x)]
      ⋀[↑(TopCat.Presheaf.stalk Osharp.obj x)]^n
        (Fin r → ↑(TopCat.Presheaf.stalk Osharp.obj x)) :=
  (A.exteriorPowerStalkEquiv n x) ≪≫ₗ exteriorPowerCongr n (koszulFreeStalkEquiv x)

/-- `exteriorKoszulStalkEquiv` takes the germ of an exterior product of generators to that of the
`e_k`. -/
theorem exteriorKoszulStalkEquiv_germ_exteriorBasisSection (n : ℕ) {x : ↥X} (U : Opens ↥X)
    (hx : x ∈ U) (i : Fin n → Fin r) :
    exteriorKoszulStalkEquiv A n x
        (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx
          (exteriorBasisSection A U n i)) =
      exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
        fun j ↦ Pi.single (i j) 1 := by
  have hc : ∀ v : Fin n → ↑(TopCat.Presheaf.stalk (koszulFreeSheaf Osharp r).val.presheaf x),
      exteriorPowerCongr n (koszulFreeStalkEquiv (Osharp := Osharp) (r := r) x)
          (exteriorPower.ιMulti
            ↑(TopCat.Presheaf.stalk Osharp.obj x) n v) =
        exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n
          fun j ↦ koszulFreeStalkEquiv x (v j) :=
    fun v ↦ exteriorPower.map_apply_ιMulti _ v
  rw [exteriorKoszulStalkEquiv, LinearEquiv.trans_apply,
    exteriorPowerStalkEquiv_germ_exteriorBasisSection A n x U hx i, hc]
  exact congrArg (exteriorPower.ιMulti ↑(TopCat.Presheaf.stalk Osharp.obj x) n)
    (funext fun j ↦ koszulFreeStalkEquiv_germ_freeSection U hx (i j))

/-- `exteriorKoszulStalkEquiv` takes the germ of `a` times an exterior product of generators to the
germ of `a` times that of the `e_k`. -/
theorem exteriorKoszulStalkEquiv_germ_smul_exteriorBasisSection (n : ℕ) {x : ↥X}
    (U : Opens ↥X) (hx : x ∈ U) (a : ↑(Osharp.obj.obj (op U))) (i : Fin n → Fin r) :
    exteriorKoszulStalkEquiv A n x
        (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx
          (a • exteriorBasisSection A U n i)) =
      TopCat.Presheaf.germ Osharp.obj U x hx a • exteriorPower.ιMulti
        ↑(TopCat.Presheaf.stalk Osharp.obj x) n fun j ↦ Pi.single (i j) 1 := by
  rw [show TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx
        (a • exteriorBasisSection A U n i) =
      germAddHom (A.exteriorPower n).val U hx (a • exteriorBasisSection A U n i) from rfl,
    germAddHom_smul, map_smul,
    show germAddHom (A.exteriorPower n).val U hx (exteriorBasisSection A U n i) =
      TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf U x hx
        (exteriorBasisSection A U n i) from rfl,
    exteriorKoszulStalkEquiv_germ_exteriorBasisSection A n U hx i]

end ExteriorFree

/-! ### Vanishing of an exterior algebra in negative degrees -/

section NegativeDegrees

universe v' u'

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {Osharp : Sheaf J CommRingCat.{u}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]
  {F : _root_.SheafOfModules.{u} (toRingCat J Osharp)}

omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}] in
/-- A sheaf of modules with only zero sections is zero. -/
theorem isZero_of_forall_section_eq_zero {M : _root_.SheafOfModules.{u} (toRingCat J Osharp)}
    (h : ∀ (U : Cᵒᵖ) (y : M.val.obj U), y = 0) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext U y
  exact h U y

/-- An exterior algebra is zero in negative degrees. -/
theorem isZero_exteriorPiece_of_neg
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras J F) {n : ℤ} (hn : n < 0) :
    IsZero (A.exterior.piece n) :=
  isZero_of_forall_section_eq_zero fun U y ↦ A.exteriorPiece_eq_zero_of_neg n hn U y

end NegativeDegrees

end DCAG.SheafOfModules
