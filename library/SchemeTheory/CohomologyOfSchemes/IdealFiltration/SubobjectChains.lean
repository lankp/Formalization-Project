/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/IdealFiltration/SubobjectChains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.SheavesOfModules.TensorDualEndomorphism
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Noetherian.Defs
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCoherentImage.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.GenericIdealPushforward
public import SchemeTheory.CohomologyOfSchemes.SupportSeparation
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support
public import SchemeTheory.PropertiesOfSchemes.IdealPowerAnnihilator

/-!
# Quotients of subobjects and chains

## Main definitions

* `DCAG.AlgebraicGeometry.CoherentDevissage.cokernelPullbackIso`,
  `DCAG.AlgebraicGeometry.CoherentDevissage.cokernelMapIso`: the quotient of two subobjects is that
  of their inverse images under an epimorphism, and of their images under a monomorphism.
* `DCAG.AlgebraicGeometry.CoherentDevissage.coproductFinSuccIso`: the last summand of a coproduct of
  copies of one object.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.AlgebraicGeometry.DevissageNoetherian (isClosed_supp_of_isCoherent
  isZero_of_supp_eq_empty)
open DCAG.AlgebraicGeometry.RegularIdealSheaf (kernelSubmodule definingIdealOfHom
  mem_definingIdealOfHom)
open DCAG.SheafOfModules.OnSpace (sheafHom)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

/-! ### Subobjects, their images, preimages and quotients -/

/-- In a short exact sequence, the image of the first homomorphism is the kernel of the second. -/
theorem map_top_eq_kernelSubobject {C : Type u} [Category C] [Abelian C] (S : ShortComplex C)
    (hS : S.ShortExact) (hf : Mono S.f) :
    (Subobject.map S.f).obj ⊤ = kernelSubobject S.g := by
  rw [Subobject.map_top, kernelSubobject]
  exact Subobject.mk_eq_mk_of_comm _ _
    (hS.fIsKernel.conePointUniqueUpToIso (limit.isLimit _))
    (hS.fIsKernel.conePointUniqueUpToIso_hom_comp (limit.isLimit _) .zero)

/-- A monomorphism and its cokernel form a short exact sequence. -/
theorem shortExact_cokernel {C : Type u} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_cokernel f

/-- For an epimorphism, the quotient of the inverse images of two subobjects is the quotient of the
subobjects. -/
def cokernelPullbackIso {C : Type u} [Category C] [Abelian C]
    {F Q : C} (q : F ⟶ Q) [Epi q]
    (B D : Subobject Q) (hBD : B ≤ D) :
    cokernel (Subobject.ofLE ((Subobject.pullback q).obj B) ((Subobject.pullback q).obj D)
      ((Subobject.pullback q).monotone hBD)) ≅
      cokernel (Subobject.ofLE B D hBD) := by
  let t := Subobject.ofLE _ _ ((Subobject.pullback q).monotone hBD)
  let v := Subobject.ofLE B D hBD
  have hp : t ≫ Subobject.pullbackπ q D = Subobject.pullbackπ q B ≫ v := by
    apply (cancel_mono D.arrow).mp
    simp only [t, v, Category.assoc, Subobject.ofLE_arrow, (Subobject.isPullback q D).w,
      (Subobject.isPullback q B).w, Subobject.ofLE_arrow_assoc]
  have houter : IsPullback (t ≫ ((Subobject.pullback q).obj D).arrow) (Subobject.pullbackπ q B) q
      (v ≫ D.arrow) := by
    simpa only [t, v, Subobject.ofLE_arrow] using (Subobject.isPullback q B).flip
  have hπ : Epi (Subobject.pullbackπ q D) := by
    have : Epi (pullback.fst D.arrow q) := Abelian.epi_pullback_of_epi_g D.arrow q
    rw [← (Subobject.isPullback q D).isoPullback_hom_fst]
    infer_instance
  let β := cokernel.map t v _ _ hp
  have : Mono β :=
    Abelian.mono_cokernel_map_of_isPullback (houter.of_right hp (Subobject.isPullback q D).flip)
  have : Epi β := epi_of_epi_fac (cokernel.π_desc t _ _)
  have : IsIso β := isIso_of_mono_of_epi β
  exact asIso β

/-- The isomorphism of a subobject with its image under a monomorphism. -/
def subobjectMapObjIso {C : Type u} [Category C]
    {A B : C} (f : A ⟶ B) [Mono f] (P : Subobject A) :
    (P : C) ≅ ((Subobject.map f).obj P : C) :=
  ((MonoOver.forget B ⋙ Over.forget B).mapIso
    ((Subobject.lowerCompRepresentativeIso (MonoOver.map f)).app P)).symm

/-- The isomorphism of a subobject with its image is compatible with the inclusions. -/
theorem subobjectMapObjIso_hom_arrow {C : Type u} [Category C]
    {A B : C} (f : A ⟶ B) [Mono f] (P : Subobject A) :
    (subobjectMapObjIso f P).hom ≫ ((Subobject.map f).obj P).arrow = P.arrow ≫ f := by
  let U : MonoOver B ⥤ C := MonoOver.forget B ⋙ Over.forget B
  let M : MonoOver A ⥤ MonoOver B := MonoOver.map f
  let e := Subobject.lowerCompRepresentativeIso M
  have hw := MonoOver.w (e.hom.app P)
  let θ := U.mapIso (e.app P)
  change θ.inv ≫ ((Subobject.lower M ⋙ Subobject.representative).obj P).arrow =
    ((Subobject.representative ⋙ M).obj P).arrow
  rw [hw.symm]
  have hθhom : θ.hom = (e.hom.app P).hom.left := rfl
  rw [← hθhom, ← Category.assoc, θ.inv_hom_id, Category.id_comp]

/-- For a monomorphism, the quotient of the images of two subobjects is the quotient of the
subobjects. -/
def cokernelMapIso {C : Type u} [Category C] [Abelian C]
    {A B : C} (f : A ⟶ B) [Mono f] (P Q : Subobject A) (hPQ : P ≤ Q) :
    cokernel (Subobject.ofLE ((Subobject.map f).obj P) ((Subobject.map f).obj Q)
      ((Subobject.map f).monotone hPQ)) ≅
      cokernel (Subobject.ofLE P Q hPQ) := by
  refine (cokernel.mapIso _ _ (subobjectMapObjIso f P) (subobjectMapObjIso f Q) ?_).symm
  apply (cancel_mono ((Subobject.map f).obj Q).arrow).mp
  simp only [Category.assoc, subobjectMapObjIso_hom_arrow, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc]

/-! ### Finite chains -/

/-- Two elements in the reflexive transitive closure of `r` are the first and the last member of a
finite sequence whose successive members are in the relation `r`. -/
theorem exists_fin_chain {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (f : Fin (n + 1) → α), f 0 = a ∧ f (Fin.last n) = b ∧
      ∀ j : Fin n, r (f j.castSucc) (f j.succ) := by
  obtain ⟨l, hl, hb⟩ := List.exists_isChain_cons_of_relationReflTransGen h
  refine ⟨l.length, fun j => (a :: l)[(j : ℕ)], rfl, ?_, fun j => ?_⟩
  · rw [← hb, List.getLast_eq_getElem]
    simp
  · exact List.isChain_iff_getElem.mp hl j (by simp)

/-- The coproduct of `n + 1` copies of `P` is the coproduct of `n` copies and `P`. -/
def coproductFinSuccIso {C : Type u} [Category C] [HasFiniteCoproducts C] (P : C) (n : ℕ) :
    (∐ fun _ : Fin (n + 1) => P) ≅ ((∐ fun _ : Fin n => P) ⨿ P) where
  hom := Sigma.desc fun j => Fin.lastCases coprod.inr
    (fun k => Sigma.ι (fun _ : Fin n => P) k ≫ coprod.inl) j
  inv := coprod.desc (Sigma.desc fun k => Sigma.ι (fun _ : Fin (n + 1) => P) k.castSucc)
    (Sigma.ι (fun _ : Fin (n + 1) => P) (Fin.last n))
  hom_inv_id := by
    refine Sigma.hom_ext _ _ fun j => ?_
    induction j using Fin.lastCases with
    | last => simp
    | cast k => simp
  inv_hom_id := by
    refine coprod.hom_ext (Sigma.hom_ext _ _ fun k => ?_) ?_
    · simp
    · simp

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
