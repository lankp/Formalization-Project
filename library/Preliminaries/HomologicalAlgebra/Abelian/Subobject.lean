/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Abelian/Subobject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.HomologicalAlgebra.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Subobject.Limits

/-!
# Subobjects in abelian categories

## Main definitions

* `CategoryTheory.Abelian.Subobject.cokernelOrderIso`: the subobjects of `X/Y` correspond to the
  subobjects of `X` that contain `Y`.
* `CategoryTheory.Abelian.Subobject.cokernelOfLEPullbackIso`: `q⁻¹(Y')/q⁻¹(X') ≅ Y'/X'` for an
  epimorphism `q`.
* `CategoryTheory.Abelian.Subobject.cokernelOfLEMapIso`: `n(X₂)/n(X₁) ≅ X₂/X₁` for a monomorphism
  `n`.

## Main results

* The subobjects of an object of an abelian category form a modular lattice.
-/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C : Type*} [Category* C] [Abelian C]

namespace MonoOver

/-- The image of the preimage of a subobject under an epimorphism is the subobject. -/
instance {X Y : C} (f : X ⟶ Y) [Epi f] (Y' : MonoOver Y) :
    IsIso ((existsPullbackAdj f).counit.app Y') := by
  let : Epi ((existsPullbackAdj f).counit.app Y').hom.left :=
    epi_of_epi_fac (factorThruImage_comp_existsPullbackAdj_counit_app_hom_left f Y')
  let : Mono ((existsPullbackAdj f).counit.app Y').hom.left := mono_of_mono_fac (MonoOver.w _)
  rw [isIso_iff_isIso_hom_left]
  apply isIso_of_mono_of_epi

end MonoOver

namespace Abelian.Subobject

open CategoryTheory.Subobject

section

variable {X Y : C} (f : X ⟶ Y)

/-- The image of `f` is the kernel of its cokernel. -/
lemma imageSubobject_eq_kernelSubobject :
    imageSubobject f = kernelSubobject (cokernel.π f) :=
  mk_eq_mk_of_comm (Limits.image.ι f) (kernel.ι (cokernel.π f)) (imageIsoImage f).symm
    (by rw [Iso.symm_hom, imageIsoImage_inv, kernel.lift_ι])

/-- The preimage of `Y'` under `f` is the kernel of `X ⟶ Y ⟶ Y/Y'`. -/
lemma pullback_eq_kernelSubobject (Y' : Subobject Y) :
    (Subobject.pullback f).obj Y' = kernelSubobject (f ≫ cokernel.π Y'.arrow) := by
  slice_lhs 0 1 => rw [← mk_arrow Y', ← imageSubobject_mono Y'.arrow,
    imageSubobject_eq_kernelSubobject, pullback_kernelSubobject]

/-- The preimage under `f` of the subobject given by a monomorphism `g` is the kernel of `f`
followed by the cokernel of `g`. -/
lemma pullback_mk_eq_kernelSubobject {A : C} (g : A ⟶ Y) [Mono g] :
    (Subobject.pullback f).obj (Subobject.mk g) = kernelSubobject (f ≫ cokernel.π g) := by
  rw [← imageSubobject_mono, imageSubobject_eq_kernelSubobject, pullback_kernelSubobject]

/-- If `f` is an epimorphism, then `f(f⁻¹(Y')) = Y'`. -/
theorem exists_pullback_eq_self_of_epi [Epi f] (Y' : Subobject Y) :
    («exists» f).obj ((Subobject.pullback f).obj Y') = Y' :=
  Quotient.inductionOn' Y' (fun _ ↦
    Quotient.sound ⟨asIso ((MonoOver.existsPullbackAdj f).counit.app _)⟩)

/-- If `f` is an epimorphism, then `f⁻¹(Y₁) ≤ f⁻¹(Y₂)` if and only if `Y₁ ≤ Y₂`. -/
theorem pullback_le_pullback_iff_of_epi (Y₁ Y₂ : Subobject Y) [Epi f] :
    (Subobject.pullback f).obj Y₁ ≤ (Subobject.pullback f).obj Y₂ ↔ Y₁ ≤ Y₂ := by
  constructor
  · intro h
    rw [← exists_pullback_eq_self_of_epi f Y₁, ← exists_pullback_eq_self_of_epi f Y₂]
    exact («exists» f).monotone h
  · intro h
    exact (Subobject.pullback f).monotone h

/-- If `f` is an epimorphism and `X'` contains the kernel of `f`, then `f⁻¹(f(X')) = X'`. -/
lemma pullback_exists_eq_self_of_epi [Epi f] (X' : Subobject X) (h : kernelSubobject f ≤ X') :
    (Subobject.pullback f).obj ((«exists» f).obj X') = X' := by
  let d := epiDesc f (cokernel.π X'.arrow) (by
    rw [← kernelSubobject_arrow' f, ← ofLE_arrow h, Category.assoc, Category.assoc,
      cokernel.condition, comp_zero, comp_zero])
  have : Epi d := epi_of_epi_fac (comp_epiDesc f (cokernel.π X'.arrow) _)
  have hX' : (Subobject.pullback f).obj (kernelSubobject d) = X' := by
    rw [pullback_mk_eq_kernelSubobject, ← comp_inv_factorThruCoimage d]
    simp only [← Category.assoc, d, comp_epiDesc, kernelSubobject_comp_mono]
    rw [← imageSubobject_eq_kernelSubobject, imageSubobject_mono, mk_arrow]
  rw [← hX', exists_pullback_eq_self_of_epi]

/-- For a subobject `X'` of the source, `f⁻¹(f(X')) = X' ⊔ Ker f`. -/
theorem pullback_exists_eq_sup (X' : Subobject X) :
    (Subobject.pullback f).obj ((«exists» f).obj X') = X' ⊔ kernelSubobject f := by
  rw [← imageSubobject_arrow_comp f, exists_comp, pullback_comp, exists_iso_map, pullback_map_self,
    kernelSubobject_comp_mono]
  let f' := (factorThruImageSubobject f)
  apply le_antisymm
  · rw [← pullback_exists_eq_self_of_epi f' (X' ⊔ kernelSubobject f') le_sup_right]
    exact (Subobject.pullback f').monotone ((«exists» f').monotone le_sup_left)
  · apply sup_le
    · exact (existsPullbackAdj f').gc.le_u_l X'
    · exact kernelSubobject_le_pullback f' _

/-- For a subobject `Y'` of the target, `f(f⁻¹(Y')) = Y' ⊓ Im f`. -/
theorem exists_pullback_eq_inf (Y' : Subobject Y) :
    («exists» f).obj ((Subobject.pullback f).obj Y') = Y' ⊓ imageSubobject f := by
  rw [← imageSubobject_arrow_comp f, exists_comp, Subobject.pullback_comp,
    exists_pullback_eq_self_of_epi, exists_pullback_eq_inf_of_mono, mk_arrow,
    imageSubobject_arrow_comp]

end

/-- The subobjects of the target of an epimorphism `f` correspond to the subobjects of the source
that contain the kernel of `f`. -/
noncomputable def epiOrderIso {X Y : C} (f : X ⟶ Y) [Epi f] :
    Subobject Y ≃o Set.Ici (kernelSubobject f) where
  toFun p := ⟨(Subobject.pullback f).obj p, by
    rw [pullback_eq_kernelSubobject]
    exact kernelSubobject_comp_le f _⟩
  invFun q := («exists» f).obj q
  left_inv p := exists_pullback_eq_self_of_epi f p
  right_inv := fun ⟨q, hq⟩ ↦ SetCoe.ext (pullback_exists_eq_self_of_epi f q hq)
  map_rel_iff' := pullback_le_pullback_iff_of_epi ..

/-- The subobjects of `X/Y` correspond to the subobjects of `X` that contain `Y`. -/
noncomputable def cokernelOrderIso {X : C} (Y : Subobject X) :
    Subobject (cokernel Y.arrow) ≃o Set.Ici Y :=
  (epiOrderIso (cokernel.π Y.arrow)).trans (Set.orderIsoOfEq _ _
    (by rw [← imageSubobject_eq_kernelSubobject, imageSubobject_mono, mk_arrow]))

end Abelian.Subobject

open Subobject Abelian.Subobject in
/-- The lattice of subobjects of an object in an abelian category is modular. -/
instance (A : C) : IsModularLattice (Subobject A) where
  sup_inf_le_assoc_of_le := by
    intro X Y Z hXZ
    suffices (⟨(X ⊔ Y) ⊓ Z, Set.mem_Ici.2 (le_inf le_sup_left hXZ)⟩ : Set.Ici X) =
      ⟨X ⊔ Y ⊓ Z, Set.mem_Ici.2 le_sup_left⟩ from (congrArg Subtype.val this).le
    apply (cokernelOrderIso X).symm.injective
    have hs (W : Subobject A) (hW : W ∈ Set.Ici X) :
        (cokernelOrderIso X).symm ⟨W, hW⟩ = («exists» (cokernel.π X.arrow)).obj W :=
      rfl
    rw [hs, hs]
    have hZ : (Subobject.pullback _).obj ((«exists» _).obj Z) = Z :=
      congrArg Subtype.val ((cokernelOrderIso X).apply_symm_apply ⟨Z, hXZ⟩)
    have hqX : («exists» _).obj X = ⊥ := (cokernelOrderIso X).symm.map_bot
    slice_lhs 0 1 =>
      rw [← hZ, Regular.exists_inf_pullback_eq_exists_inf,
      (existsPullbackAdj (cokernel.π X.arrow)).gc.l_sup, hqX, bot_sup_eq,
      ← Regular.exists_inf_pullback_eq_exists_inf, hZ,
      ← bot_sup_eq ((«exists» (cokernel.π X.arrow)).obj (Y ⊓ Z)),
      ← (cokernelOrderIso X).symm.map_bot]
    exact (existsPullbackAdj _).gc.l_sup.symm

namespace Abelian.Subobject

open CategoryTheory.Subobject

/-- The preimage of `Y' + f(X')` under `f` is `f⁻¹(Y') + X'`. -/
theorem pullback_sup_exists {X Y : C} (f : X ⟶ Y) (X' : Subobject X) (Y' : Subobject Y) :
    (Subobject.pullback f).obj (Y' ⊔ («exists» f).obj X') = (Subobject.pullback f).obj Y' ⊔ X' := by
  have h : («exists» f).obj X' ≤ imageSubobject f :=
    (exists_obj_top f).symm ▸ («exists» f).monotone le_top
  have h' : («exists» f).obj ((Subobject.pullback f).obj (Y' ⊔ («exists» f).obj X')) =
      («exists» f).obj ((Subobject.pullback f).obj Y' ⊔ X') := by
    rw [exists_pullback_eq_inf, (existsPullbackAdj f).gc.l_sup, exists_pullback_eq_inf, sup_comm Y',
      sup_inf_assoc_of_le Y' h, sup_comm]
  have h'' := congrArg (Subobject.pullback f).obj h'
  rwa [pullback_exists_eq_sup, pullback_exists_eq_sup,
    sup_eq_left.2 (kernelSubobject_le_pullback f _),
    sup_eq_left.2 ((kernelSubobject_le_pullback f _).trans le_sup_left)] at h''

section Pullback

variable {Y E : C} (q : Y ⟶ E)

variable [Epi q]

/-- The morphism `q⁻¹(Y') ⟶ Y'` given by an epimorphism `q` is an epimorphism. -/
instance epi_pullbackπ (Y' : Subobject E) : Epi (pullbackπ q Y') :=
  Abelian.epi_fst_of_isLimit _ _ (isPullback q Y').isLimit

/-- For an epimorphism `q` and subobjects `X' ≤ Y'` of its target, `q⁻¹(Y') ⟶ Y'/X'` is a cokernel
of `q⁻¹(X') ⟶ q⁻¹(Y')`. -/
noncomputable def isColimitPullbackπCokernelCofork {X' Y' : Subobject E} (h : X' ≤ Y') :
    IsColimit (CokernelCofork.ofπ (f := ofLE _ _ ((Subobject.pullback q).monotone.imp h))
      (pullbackπ q Y' ≫ cokernel.π (ofLE X' Y' h))
      (by rw [ofLE_pullback_comp_pullbackπ_assoc q h, cokernel.condition, comp_zero])) := by
  refine CokernelCofork.IsColimit.ofπ' _ _ fun {T} ψ hψ ↦ ?_
  have hκ : kernel.ι (pullbackπ q Y') ≫ ψ = 0 := by
    have hF : ((Subobject.pullback q).obj X').Factors
        (kernel.ι (pullbackπ q Y') ≫ ((Subobject.pullback q).obj Y').arrow) :=
      pullback_factors q X' _ (by
        rw [Category.assoc, ← (isPullback q Y').w, kernel.condition_assoc, zero_comp]
        exact factors_zero)
    have hv : factorThru _ _ hF ≫ ofLE _ _ ((Subobject.pullback q).monotone.imp h) =
        kernel.ι (pullbackπ q Y') := by
      rw [← cancel_mono ((Subobject.pullback q).obj Y').arrow, Category.assoc, ofLE_arrow,
        factorThru_arrow]
    rw [← hv, Category.assoc, hψ, comp_zero]
  have hψ' : ofLE X' Y' h ≫ Abelian.epiDesc (pullbackπ q Y') ψ hκ = 0 := by
    rw [← cancel_epi (pullbackπ q X'), ← ofLE_pullback_comp_pullbackπ_assoc,
      Abelian.comp_epiDesc, hψ, comp_zero]
  exact ⟨cokernel.desc _ _ hψ', by simp⟩

/-- For an epimorphism `q` and subobjects `X' ≤ Y'` of its target, `q⁻¹(Y')/q⁻¹(X') ≅ Y'/X'`. -/
noncomputable def cokernelOfLEPullbackIso {X' Y' : Subobject E} (h : X' ≤ Y') :
    cokernel (ofLE _ _ ((Subobject.pullback q).monotone.imp h)) ≅ cokernel (ofLE X' Y' h) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (isColimitPullbackπCokernelCofork q h)

end Pullback

section Map

variable {Y A : C} (n : Y ⟶ A) [Mono n]

/-- For a monomorphism `n` and subobjects `X₁ ≤ X₂` of its source, `n(X₂)/n(X₁) ≅ X₂/X₁`. -/
noncomputable def cokernelOfLEMapIso {X₁ X₂ : Subobject Y} (h : X₁ ≤ X₂) :
    cokernel (ofLE _ _ ((map n).monotone.imp h)) ≅ cokernel (ofLE X₁ X₂ h) :=
  cokernel.mapIso _ _ (mapObjIso n X₁) (mapObjIso n X₂) (by
    rw [← cancel_mono (X₂.arrow ≫ n), Category.assoc, Category.assoc, ofLE_arrow_assoc,
      mapObjIso_hom_arrow, mapObjIso_hom_arrow, ofLE_arrow])

end Map

end Abelian.Subobject

end CategoryTheory
