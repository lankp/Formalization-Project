/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuotientRingSheafOpenSubspaceIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentQuotientIso
public import Preliminaries.ModulesOnSites.Sheaf.QuotientRingSheafOpenSubspace

/-!
# The ideal of a morphism on an open subspace
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.Sites

/-- A sieve on `F(V)` is a covering sieve if and only if its preimage in the sieves on `V` is, for a
continuous and cocontinuous functor `F`. -/
theorem functorPullback_mem_iff {Cs : Type*} [Category Cs] {Ct : Type*} [Category Ct]
    (Js : GrothendieckTopology Cs) (Jt : GrothendieckTopology Ct) (F : Cs ⥤ Ct)
    (hF : CoverPreserving Js Jt F) [F.IsCocontinuous Js Jt]
    {V : Cs} (S : Sieve (F.obj V)) :
    Sieve.functorPullback F S ∈ Js V ↔ S ∈ Jt (F.obj V) := by
  refine ⟨fun h ↦ Jt.superset_covering ?_ (hF.cover_preserve h), fun h ↦ F.cover_lift Js Jt h⟩
  rintro T g ⟨W, w, v, hw, rfl⟩
  exact S.downward_closed hw v

section

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {O : Sheaf J CommRingCat.{u}} [HasWeakSheafify J CommRingCat.{u}]

/-- The morphism `O ⟶ O/I` is locally surjective. -/
instance isLocallySurjective_quotientRingHom (I : IdealSubsheaf O) :
    Presheaf.IsLocallySurjective J (quotientRingHom I).hom where
  imageSieve_mem {_X} y :=
    haveI := isLocallySurjective_toQuotientRingSheaf I
    Presheaf.imageSieve_mem J (toQuotientRingSheaf I).hom y

end

end DCAG.Sites

namespace DCAG.SheafOfModules

open DCAG.Sites
open _root_.SheafOfModules.GradedAlgebra

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The structure sheaf of the open subspace `U`. -/
abbrev openSubspaceSheaf : Sheaf (Opens.grothendieckTopology ↥U) CommRingCat.{u} :=
  (openSubspace U).sheaf

/-- The sheaf of rings `O_X|_U` on the localized site. -/
abbrev sliceRingSheaf : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (X.sheaf.over U)

/-- The sheaf of rings `O_U` on the open subspace. -/
abbrev openSubspaceRing : Sheaf (Opens.grothendieckTopology ↥U) RingCat.{u} :=
  DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (openSubspaceSheaf U)

/-- A morphism from `O_X|_U` on the localized site, as one on the open subspace. -/
abbrev openSubspaceQuotientHom
    {R' : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u}}
    (α : sliceRingSheaf U ⟶ R') :
    openSubspaceRing U ⟶ openSubspaceRingSheaf U (R' := R') :=
  (openSubspaceRingPushforward U).map α

/-- If `α` is locally surjective, then so is `openSubspaceQuotientHom U α`. -/
instance isLocallySurjective_openSubspaceQuotientHom
    {R' : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u}}
    (α : sliceRingSheaf U ⟶ R')
    [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) α.hom] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥U)
      (openSubspaceQuotientHom U α).hom :=
  Presheaf.isLocallySurjective_whisker (Opens.grothendieckTopology ↥U)
    ((Opens.grothendieckTopology X.carrier).over U) (openSubspaceSiteFunctor U) α.hom

/-- The local closures of two submodules that correspond on `U` correspond. -/
theorem mem_localClosure_openSubspace_iff
    (N : (_root_.SheafOfModules.unit (sliceRingSheaf U)).val.Submodule)
    (N' : (_root_.SheafOfModules.unit (openSubspaceRing U)).val.Submodule)
    (hN : ∀ (V : (Opens ↥U)ᵒᵖ)
        (s : (_root_.SheafOfModules.unit (openSubspaceRing U)).val.obj V),
      s ∈ N'.obj V ↔ s ∈ N.obj (op ((openSubspaceSiteFunctor U).obj V.unop)))
    (V : (Opens ↥U)ᵒᵖ)
    (s : (_root_.SheafOfModules.unit (openSubspaceRing U)).val.obj V) :
    s ∈ (localClosure _ N').obj V ↔
      s ∈ (localClosure _ N).obj (op ((openSubspaceSiteFunctor U).obj V.unop)) := by
  refine Iff.trans (mem_localClosure_obj N' V s) (Iff.trans ?_
    (mem_localClosure_obj N (op ((openSubspaceSiteFunctor U).obj V.unop)) s).symm)
  rw [show N'.toSubfunctor.sieveOfSection s =
      Sieve.functorPullback (openSubspaceSiteFunctor U)
        (N.toSubfunctor.sieveOfSection s) from by
    ext W g
    exact hN (op W) _]
  exact functorPullback_mem_iff _ _ _ (Functor.IsDenseSubsite.coverPreserving _ _ _) _

variable [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}]

omit [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
/-- Morphisms to `O_X|_U` and `O_U` with the same images on sections generate the same ideal. -/
theorem sectionIdeal_idealOfHom_openSubspace
    {F : _root_.SheafOfModules.{u} (sliceRingSheaf U)}
    (φ : F ⟶ _root_.SheafOfModules.unit (sliceRingSheaf U))
    {F' : _root_.SheafOfModules.{u} (openSubspaceRing U)}
    (φ' : F' ⟶ _root_.SheafOfModules.unit (openSubspaceRing U))
    (hφ : ∀ (V : (Opens ↥U)ᵒᵖ)
        (s : (_root_.SheafOfModules.unit (openSubspaceRing U)).val.obj V),
      (∃ m, φ'.val.app V m = s) ↔
        (∃ m, φ.val.app (op ((openSubspaceSiteFunctor U).obj V.unop)) m = s))
    (V : (Opens ↥U)ᵒᵖ) :
    sectionIdeal (idealOfHom (O := openSubspaceSheaf U) φ') V =
      sectionIdeal (idealOfHom (O := X.sheaf.over U) φ)
        (op ((openSubspaceSiteFunctor U).obj V.unop)) :=
  SetLike.ext fun s ↦
    mem_localClosure_openSubspace_iff U (presheafRangeSubmodule φ.val)
      (presheafRangeSubmodule φ'.val)
      (fun W t ↦
        ((mem_presheafRangeSubmodule_obj φ'.val W t).trans ((hφ W t).trans
          (mem_presheafRangeSubmodule_obj φ.val _ t).symm)))
      V s

omit [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}] in
/-- The ideal of a morphism to `O_X|_U`, read on the open subspace, is that of the morphism there.
-/
theorem sectionIdeal_idealOfHom_openSubspaceEquiv
    {F : _root_.SheafOfModules.{u} (sliceRingSheaf U)}
    (φ : F ⟶ _root_.SheafOfModules.unit (sliceRingSheaf U)) (V : (Opens ↥U)ᵒᵖ) :
    sectionIdeal (idealOfHom (O := openSubspaceSheaf U)
        ((openSubspaceEquiv U).functor.map φ)) V =
      sectionIdeal (idealOfHom (O := X.sheaf.over U) φ)
        (op ((openSubspaceSiteFunctor U).obj V.unop)) :=
  sectionIdeal_idealOfHom_openSubspace U φ ((openSubspaceEquiv U).functor.map φ)
    (fun _ _ ↦ Iff.rfl) V

variable (I : DCAG.Sites.IdealSubsheaf.{u, u, u} (X.sheaf.over U))
  (I' : DCAG.Sites.IdealSubsheaf.{u, u, u} (openSubspaceSheaf U))
  (hI' : ∀ V : (Opens ↥U)ᵒᵖ, sectionIdeal I' V =
    sectionIdeal I (op ((openSubspaceSiteFunctor U).obj V.unop)))

include hI' in
/-- The isomorphism of the two quotients of `O_U`. -/
abbrev openSubspaceQuotientCompare :
    DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (quotientRingSheaf.{u, u, u} I') ⟶
      openSubspaceRingSheaf U
        (R' := DCAG.SheafOfModules.Tensor.ringSheaf.{u, u, u} (quotientRingSheaf.{u, u, u} I)) :=
  (openSubspaceRingQuotientIso U I I' hI').hom

include hI' in
/-- The isomorphism of the two quotients is locally surjective. -/
instance isLocallySurjective_openSubspaceQuotientCompare :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥U)
      (openSubspaceQuotientCompare U I I' hI').hom :=
  Sheaf.isLocallySurjective_of_iso (openSubspaceRingQuotientIso U I I' hI').hom

/-- The isomorphism of the two quotients respects the morphisms from `O_U`. -/
theorem quotientRingHom_comp_openSubspaceRingQuotientIso_hom' :
    quotientRingHom I' ≫ openSubspaceQuotientCompare U I I' hI' =
      openSubspaceQuotientHom U (quotientRingHom I) :=
  quotientRingHom_comp_openSubspaceRingQuotientIso_hom U I I' hI'

include hI' in
/-- If the kernel of `O_U ⟶ O_U/I'` annihilates `A`, then so does that to the other quotient. -/
theorem smul_eq_zero_of_mem_ker_openSubspaceRingPushforward
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} (openSubspaceRing U))
    (hA : ∀ (n : ℤ) (V : (Opens ↥U)ᵒᵖ)
      (b : (openSubspaceRing U).obj.obj V),
      b ∈ RingHom.ker ((quotientRingHom I').hom.app V).hom →
        ∀ m : (A.piece n).val.obj V, b • m = 0)
    (n : ℤ) (V : (Opens ↥U)ᵒᵖ) (b : (openSubspaceRing U).obj.obj V)
    (hb : b ∈ RingHom.ker
      ((openSubspaceQuotientHom U (quotientRingHom I)).hom.app V).hom)
    (m : (A.piece n).val.obj V) : b • m = 0 :=
  hA n V b (ChangeOfRings.ker_eq_ker_of_ringIso (quotientRingHom I')
    (openSubspaceQuotientHom U (quotientRingHom I))
    (openSubspaceQuotientCompare U I I' hI')
    (quotientRingHom_comp_openSubspaceRingQuotientIso_hom' U I I' hI')
    (openSubspaceRingQuotientIso U I I' hI') rfl V ▸ hb) m

/-- If the descent of `A` to one quotient of `O_U` is the exterior algebra of its degree-one piece,
then so is that to the other. -/
theorem isExteriorAlgebra_descend_openSubspaceRingQuotient
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} (openSubspaceRing U))
    (hA : ∀ (n : ℤ) (V : (Opens ↥U)ᵒᵖ)
      (b : (openSubspaceRing U).obj.obj V),
      b ∈ RingHom.ker ((quotientRingHom I').hom.app V).hom →
        ∀ m : (A.piece n).val.obj V, b • m = 0)
    {M : _root_.SheafOfModules.{u}
      (openSubspaceRingSheaf U (R' := toRingCat ((Opens.grothendieckTopology X.carrier).over U)
        (quotientRingSheaf.{u, u, u} I)))}
    {ι : M ⟶ (descend (openSubspaceQuotientHom U (quotientRingHom I)) A
      (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U I I' hI' A hA)).piece 1}
    (h : IsExteriorAlgebra (descend (quotientRingHom I') A hA)
      (genScalarRestrict (openSubspaceQuotientCompare U I I' hI') ι ≫
        (descendRingIsoHom (quotientRingHom I')
          (openSubspaceQuotientHom U (quotientRingHom I))
          (openSubspaceQuotientCompare U I I' hI')
          (quotientRingHom_comp_openSubspaceRingQuotientIso_hom' U I I' hI') A hA
          (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U I I' hI' A hA)).app 1)) :
    IsExteriorAlgebra (descend (openSubspaceQuotientHom U (quotientRingHom I)) A
      (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U I I' hI' A hA)) ι :=
  isExteriorAlgebra_descend_of_ringIso (quotientRingHom I')
    (openSubspaceQuotientHom U (quotientRingHom I))
    (openSubspaceQuotientCompare U I I' hI')
    (quotientRingHom_comp_openSubspaceRingQuotientIso_hom' U I I' hI') A hA
    (smul_eq_zero_of_mem_ker_openSubspaceRingPushforward U I I' hI' A hA) h

end DCAG.SheafOfModules
