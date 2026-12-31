/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulExteriorLocalBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.RingedSpace.PrecedingIdealSections
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafStalkBasis
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.SheavesOfModules.RegularSequence.KoszulQuotientIdentification

/-!
# Local bases of the exterior powers of a finite free sheaf of modules

## Main results

* `DCAG.RegularSequence.exteriorKoszulStalkEquiv_germ_sum`: the germ of a linear combination of the
  exterior products of basis sections is the linear combination of the basis vectors of the stalk
  with the germs of the coefficients.
* `DCAG.RegularSequence.exists_restrict_eq_sum_smul_exteriorBasisSection`: every section of an
  exterior power is, near every point, a linear combination of the exterior products of basis
  sections.

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open scoped ExteriorAlgebra

universe u

namespace DCAG.RegularSequence

open DCAG.SheafOfModules

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}
  {r : ℕ}
  (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras (Opens.grothendieckTopology ↥X)
    (koszulFreeSheaf Osharp r))

/-- The germ of a linear combination of the exterior products of basis sections is the linear
combination of the basis vectors of the stalk with the germs of the coefficients. -/
theorem exteriorKoszulStalkEquiv_germ_sum (n : ℕ) {x : ↥X} (W : Opens ↥X) (hxW : x ∈ W)
    (a : ↑(Set.powersetCard (Fin r) n) → Osharp.obj.obj (op W)) :
    exteriorKoszulStalkEquiv A n x
        (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf W x hxW
          (∑ t, a t • exteriorBasisSection A W n (wedgeIndex n t)))
      = ∑ t, TopCat.Presheaf.germ Osharp.obj W x hxW (a t) •
          wedgeBasis ↑(TopCat.Presheaf.stalk Osharp.obj x) r n t := by
  refine (map_sum ((exteriorKoszulStalkEquiv A n x).toLinearMap.toAddMonoidHom.comp
    (germAddHom (A.exteriorPower n).val W hxW)) _ _).trans (Finset.sum_congr rfl fun t _ ↦ ?_)
  refine (exteriorKoszulStalkEquiv_germ_smul_exteriorBasisSection A n W hxW (a t)
    (wedgeIndex n t)).trans ?_
  rw [wedgeBasis_apply]


/-- The restriction of a linear combination of the exterior products of basis sections. -/
private theorem map_sum_smul_exteriorBasisSection (n : ℕ) {V W : Opens ↥X} (i : W ⟶ V)
    (a : ↑(Set.powersetCard (Fin r) n) → Osharp.obj.obj (op V)) :
    (A.exteriorPower n).val.map i.op (∑ t, a t • exteriorBasisSection A V n (wedgeIndex n t)) =
      ∑ t, Osharp.obj.map i.op (a t) • exteriorBasisSection A W n (wedgeIndex n t) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ (PresheafOfModules.map_smul _ _ _ _).trans ?_
  exact congrArg _ (map_exteriorBasisSection A i.op n (wedgeIndex n t))

/-- Every section of an exterior power is, near every point, a linear combination of the exterior
products of basis sections. -/
theorem exists_restrict_eq_sum_smul_exteriorBasisSection (n : ℕ) {x : ↥X} (V : Opens ↥X)
    (hx : x ∈ V) (y : (A.exteriorPower n).val.obj (op V)) :
    ∃ (W : Opens ↥X) (hWV : W ≤ V) (_ : x ∈ W)
      (a : ↑(Set.powersetCard (Fin r) n) → Osharp.obj.obj (op W)),
      (A.exteriorPower n).val.map (homOfLE hWV).op y =
        ∑ t, a t • exteriorBasisSection A W n (wedgeIndex n t) := by
  classical
  obtain ⟨U₀, hx₀, σ, hσ⟩ := DCAG.AlgebraicGeometry.RegularIdealSheaf.exists_common_germ_presheaf
    Osharp.obj x (fun t ↦ (wedgeBasis ↑(TopCat.Presheaf.stalk Osharp.obj x) r n).repr
      (exteriorKoszulStalkEquiv A n x
        (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf V x hx y)) t)
    (Finset.univ : Finset ↑(Set.powersetCard (Fin r) n))
  have hxW₁ : x ∈ U₀ ⊓ V := ⟨hx₀, hx⟩
  have hgerm : TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf (U₀ ⊓ V) x hxW₁
        (∑ t, Osharp.obj.map (homOfLE (inf_le_left : U₀ ⊓ V ≤ U₀)).op (σ t) •
          exteriorBasisSection A (U₀ ⊓ V) n (wedgeIndex n t))
      = TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf V x hx y := by
    refine (exteriorKoszulStalkEquiv A n x).injective ?_
    rw [exteriorKoszulStalkEquiv_germ_sum]
    have hc : ∀ t : ↑(Set.powersetCard (Fin r) n),
        TopCat.Presheaf.germ Osharp.obj (U₀ ⊓ V) x hxW₁
            (Osharp.obj.map (homOfLE (inf_le_left : U₀ ⊓ V ≤ U₀)).op (σ t))
          = (wedgeBasis ↑(TopCat.Presheaf.stalk Osharp.obj x) r n).repr
            (exteriorKoszulStalkEquiv A n x
              (TopCat.Presheaf.germ (A.exteriorPower n).val.presheaf V x hx y)) t :=
      fun t ↦ (TopCat.Presheaf.germ_res_apply Osharp.obj _ x hxW₁ (σ t)).trans
        (hσ t (Finset.mem_univ t))
    simp_rw [hc]
    exact Module.Basis.sum_repr _ _
  obtain ⟨W, hxW, iW₁, iV, hWeq⟩ := TopCat.Presheaf.germ_eq
    (A.exteriorPower n).val.presheaf x hxW₁ hx _ y hgerm
  refine ⟨W, leOfHom iV, hxW, fun t ↦ Osharp.obj.map iW₁.op
    (Osharp.obj.map (homOfLE (inf_le_left : U₀ ⊓ V ≤ U₀)).op (σ t)), ?_⟩
  exact hWeq.symm.trans (map_sum_smul_exteriorBasisSection A n iW₁ _)


end DCAG.RegularSequence

end
