/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/PrincipalOpens/GradedSectionInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.PropertiesOfSchemes.ModuleSectionExtension.Localization
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.GradedSectionsCore

/-!
# Sections of twists that agree on a nonvanishing open

Let `L` be an invertible module on a scheme `X` with a global section `s`, and `H` a module.

## Main definitions

* `DCAG.SheafOfModules.twistSectionByPower`: multiplication of a section of `H ⊗ L^{⊗ n}` by
  `s ^ m`.
* `DCAG.SheafOfModules.HasTwistedCompactAnnihilation`: two sections of `H ⊗ L^{⊗ n}` over a
  quasi-compact open `W` that agree on `W ∩ X_s` agree after multiplication by every large power of
  `s`.

## Main results

* `DCAG.SheafOfModules.hasTwistedCompactAnnihilation`: this holds for `H` quasi-coherent.

## Implementation notes

The lemmas on restriction are stated for an arbitrary sheaf of modules, since unification is slow on
the tensor products to which they are applied.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0B5L](https://stacks.math.columbia.edu/tag/0B5L)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
* [Stacks Project, Tag 0B8M](https://stacks.math.columbia.edu/tag/0B8M)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open CategoryTheory _root_.AlgebraicGeometry TopologicalSpace Opposite DirectSum Limits
open scoped _root_.TensorProduct

universe u

attribute [local implicit_reducible] _root_.SheafOfModules.forget
  PresheafOfModules.restrictScalars

section TwistedSectionAnnihilator

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

attribute [local implicit_reducible] ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

open MonoidalCategory

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv
  DCAG.SchemeModulesSpelling.sectionRingGradedRing
  DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

variable (H : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

attribute [local instance] moduleOfSections

/-- Let `A` be quasi-coherent and `U` an affine open inside an open that trivializes `P`. A section
of `A ⊗ P` over `U` that vanishes on the basic open of `r` is killed by a power of `r`. -/
private lemma exists_pow_smul_tensorSection_eq_zero
    {Y : Scheme.{u}} {A P : Y.Modules} [A.IsQuasicoherent]
    {U V : Y.Opens} (hU : IsAffineOpen U) (hUV : U ≤ V)
    (e : P.over V ≅ _root_.SheafOfModules.unit
      ((structureSheafRing Y.toRingedSpace).over V)) (r : Γ(Y, U))
    (t : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing Y),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing Y)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf Y))⟩).obj (A)).obj (P))).val.obj
      (op U))
    (ht : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing Y),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing Y)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf Y))⟩).obj (A)).obj (P))).val.map
        (homOfLE (Y.basicOpen_le r)).op t = 0) :
    ∃ N : ℕ, r ^ N • t = 0 := by
  let E := tensorOverUnitIso A P V e
  let B := op (Over.mk (homOfLE hUV))
  let a : A.val.obj (op U) := E.hom.val.app B t
  have ha : A.val.map (homOfLE (Y.basicOpen_le r)).op a = 0 := by
    have hn := PresheafOfModules.naturality_apply E.hom.val
      (op (Over.homMk (homOfLE (Y.basicOpen_le r)) :
        Over.mk (homOfLE ((Y.basicOpen_le r).trans hUV)) ⟶ Over.mk (homOfLE hUV))) t
    refine hn.symm.trans ?_
    refine Eq.trans (congrArg
      ((E.hom.val.app (op (Over.mk (homOfLE ((Y.basicOpen_le r).trans hUV))))).hom) ht) ?_
    exact map_zero _
  obtain ⟨N, hN⟩ := DCAG.ModuleSectionExtension.exists_pow_smul_eq_zero A hU r a ha
  have hiso : IsIso (E.hom.val.app B) :=
    ((PresheafOfModules.evaluation _ B).mapIso
      ((_root_.SheafOfModules.forget _).mapIso E)).isIso_hom
  have h1 := (LinearMap.map_smul ((E.hom.val.app B)).hom (r ^ N) t).trans hN
  exact ⟨N, (ConcreteCategory.bijective_of_isIso (E.hom.val.app B)).injective
    (h1.trans (map_zero _).symm)⟩

/-- Every neighbourhood of `x` contains an affine open neighbourhood `W` on which `L^{⊗ n}` is
trivial and `s = r • l` for a function `r` whose basic open lies in the nonvanishing open of `s`. -/
private theorem exists_isAffineOpen_localEquation_and_trivialization (n : ℕ) (s : L.sections)
    {x : X} (Z : X.Opens) (hxZ : x ∈ Z) :
    ∃ (W V : X.Opens) (r : (sectionSiteRing X).obj (op W)) (l : L.val.obj (op W)),
      x ∈ W ∧ IsAffineOpen W ∧ W ≤ Z ∧ W ≤ V ∧ s.eval (op W) = r • l ∧
        X.basicOpen r ≤ nonvanishingOpen L s ∧
        Nonempty ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X)
            L (n : ℤ)).over V ≅
          _root_.SheafOfModules.unit ((structureSheafRing X.toRingedSpace).over V)) := by
  obtain ⟨W₀, hxW₀, b₀, hb₀⟩ := exists_bijective_smul_of_isInvertible L x
  have hPinv : IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)) :=
    TensorPower.isInvertible_tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)
  obtain ⟨V, hxV, ⟨eP⟩⟩ := exists_mem_over_iso_unit
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)) x
  obtain ⟨W, hWaff, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ W₀ ⊓ V ⊓ Z from ⟨⟨hxW₀, hxV⟩, hxZ⟩)
  have hWW₀ : W ≤ W₀ := fun z hz ↦ (hWsub hz).1.1
  have hWV : W ≤ V := fun z hz ↦ (hWsub hz).1.2
  have hWZ : W ≤ Z := fun z hz ↦ (hWsub hz).2
  obtain ⟨r, l, hs, hr⟩ := exists_scalar_section_of_generator L s
    (generatorRestrict L hWW₀ ⟨b₀, hb₀⟩)
  exact ⟨W, V, r, l, hxW, hWaff, hWZ, hWV, hs, hr, ⟨eP⟩⟩

end TwistedSectionAnnihilator

section GradedSectionLocalization

attribute [-instance] CategoryTheory.GrothendieckTopology.IsLocalSite.toHasLimitsOfShape

attribute [local implicit_reducible] ModuleCat.restrictScalars
  ModuleCat.RestrictScalars.obj' TensorSheafification.structureSheaf
  DCAG.SheafOfModules.Tensor.ringSheaf

variable (X : Scheme.{u})
  (L : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
  [IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

attribute [local instance] DCAG.SheafOfModules.tensorRightEquiv
  DCAG.SchemeModulesSpelling.sectionRingGradedRing
  DCAG.SchemeModulesSpelling.sectionRingGradingGradedRing

variable (H : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

variable (F : X.Modules)

/-- Restriction along a composite of inclusions of opens. -/
private theorem module_map_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U V W : Opens X.toRingedSpace} (f : U ⟶ V) (g : V ⟶ W) (m : M.val.obj (op W)) :
    M.val.presheaf.map f.op (M.val.presheaf.map g.op m) =
      M.val.presheaf.map (g.op ≫ f.op) m :=
  (ConcreteCategory.comp_apply (M.val.presheaf.map g.op) (M.val.presheaf.map f.op) m).symm.trans
    (congrArg (fun k ↦ k m) (M.val.presheaf.map_comp g.op f.op)).symm

/-- Restriction from `U₁` to `U₂` and then to `U₃` is restriction from `U₁` to `U₃`. -/
private theorem res_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ U₃ : Opens X.toRingedSpace} (h₁₂ : U₂ ≤ U₁) (h₂₃ : U₃ ≤ U₂)
    (m : M.val.obj (op U₁)) :
    M.val.map (homOfLE h₂₃).op (M.val.map (homOfLE h₁₂).op m) =
      M.val.map (homOfLE (h₂₃.trans h₁₂)).op m :=
  (module_map_comp X M (homOfLE h₂₃) (homOfLE h₁₂) m).trans
    (congrArg (fun φ ↦ M.val.presheaf.map φ m) (Subsingleton.elim _ _))

/-- Restriction from `U₁` to `U₃` does not depend on the open through which it is computed. -/
private theorem res_eq_res
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ U₃ V : Opens X.toRingedSpace} (h₁₂ : U₂ ≤ U₁) (h₂₃ : U₃ ≤ U₂)
    (k₁ : V ≤ U₁) (k₂ : U₃ ≤ V) (m : M.val.obj (op U₁)) :
    M.val.map (homOfLE h₂₃).op (M.val.map (homOfLE h₁₂).op m) =
      M.val.map (homOfLE k₂).op (M.val.map (homOfLE k₁).op m) :=
  (res_comp X M h₁₂ h₂₃ m).trans (res_comp X M k₁ k₂ m).symm

/-- If `a` and `b` agree on `V`, which contains the basic open of a function `r` on `U₂`, then the
difference of their restrictions to `U₂` vanishes on the basic open of `r`. -/
private theorem map_basicOpen_map_sub_eq_zero
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ V : Opens X.toRingedSpace} (h₂ : U₂ ≤ U₁) (k : V ≤ U₁)
    (r : (sectionSiteRing X).obj (op U₂)) (hbk : X.basicOpen r ≤ V)
    (a b : M.val.obj (op U₁))
    (hab : M.val.map (homOfLE k).op a = M.val.map (homOfLE k).op b) :
    M.val.map (homOfLE (X.basicOpen_le r)).op
        (M.val.map (homOfLE h₂).op a - M.val.map (homOfLE h₂).op b) = 0 := by
  rw [map_sub, res_eq_res X M h₂ (X.basicOpen_le r) k hbk a,
    res_eq_res X M h₂ (X.basicOpen_le r) k hbk b, hab, sub_self]

/-- The restriction of a global section to `U₁` and then to `U₂` is its restriction to `U₂`. -/
private theorem res_terminal_comp
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    {U₁ U₂ : Opens X.toRingedSpace} (h : U₂ ≤ U₁)
    (m : M.val.obj (op (⊤_ (Opens X.toRingedSpace.toPresheafedSpace)))) :
    M.val.map (homOfLE h).op (M.val.map (terminal.from U₁).op m) =
      M.val.map (terminal.from U₂).op m :=
  (module_map_comp X M (homOfLE h) (terminal.from U₁) m).trans
    (congrArg (fun φ ↦ M.val.presheaf.map φ m) (Subsingleton.elim _ _))

/-- The product of a section of `H` and a section of `L^{⊗ n}` commutes with restriction. -/
private theorem tensorSectionAtOpen_res (n : ℕ)
    {U V : Opens X.toRingedSpace} (hVU : V ≤ U) (t : H.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))).val.map
        (homOfLE hVU).op (tensorSectionAtOpen X L H U n t q) =
      tensorSectionAtOpen X L H V n (H.val.map (homOfLE hVU).op t)
        ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ)).val.map
          (homOfLE hVU).op q) :=
  tensorSectionsAt_restrict X H
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
    (homOfLE hVU).op t q

/-- If `s ^ N = r ^ N • q` on an open, then the product of `c` and `s ^ N` is that of `r ^ N • c`
and `q`. -/
private theorem tensorSectionAtOpen_map_terminal_sectionPower
    (A : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (s : L.sections)
    {U : Opens X.toRingedSpace} (N : ℕ) (r : (sectionSiteRing X).obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (N : ℤ)).val.obj (op U))
    (hq : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ)).val.map
      (terminal.from U).op (sectionPower X L s N) = r ^ N • q)
    (c : A.val.obj (op U)) :
    tensorSectionAtOpen X L A U N c
        ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ)).val.map
          (terminal.from U).op (sectionPower X L s N)) =
      tensorSectionAtOpen X L A U N (r ^ N • c) q := by
  rw [hq]
  exact (tensorSectionsAt_smul_comm X A
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (N : ℤ))
    (op U) (r ^ N) c q).symm

/-- Two sections of a module that agree on the members of an open cover are equal. -/
private theorem sections_eq_of_open_cover
    {R : Sheaf (Opens.grothendieckTopology X.toRingedSpace.carrier) RingCat.{u}}
    (M : SheafOfModules.{u} R)
    (W : Opens X.toRingedSpace) {ι : Type*} (V : ι → Opens X.toRingedSpace)
    (hV : ∀ i, V i ≤ W) (hcover : ∀ x : X, x ∈ W → ∃ i, x ∈ V i)
    (a b : M.val.obj (op W))
    (h : ∀ i, M.val.map (homOfLE (hV i)).op a = M.val.map (homOfLE (hV i)).op b) : a = b := by
  apply TopCat.Presheaf.IsSheaf.section_ext (U := op W) M.isSheaf
  intro x hx
  obtain ⟨i, hxi⟩ := hcover x hx
  exact ⟨V i, hV i, hxi, h i⟩

/-- The isomorphism `(H ⊗ L^{⊗ n}) ⊗ L^{⊗ m} ≅ H ⊗ L^{⊗ (n + m)}`. -/
noncomputable def twistedPowerAddIso (n m : ℕ) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing
        X), Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))))).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (m : ℤ)))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L
          ((n + m : ℕ) : ℤ)))) :=
  Invertible.tensorProductAssociator (sectionSiteRing X) (sectionSiteSheaf X) H
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
      (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) ≪≫
    Invertible.tensorProductIso (sectionSiteRing X) (sectionSiteSheaf X) (Iso.refl H)
      (TensorPower.coherentMulIso (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ) (m : ℤ) ≪≫
        TensorPower.tensorPowerReindex (sectionSiteRing X) (sectionSiteSheaf X) L
          (Int.natCast_add n m).symm)

/-- The product of a section of `H ⊗ L^{⊗ n}` over an open and `s ^ m`, as a section of
`H ⊗ L^{⊗ (n + m)}`. -/
noncomputable def twistSectionByPower (s : L.sections) (n m : ℕ)
    (U : Opens X.toRingedSpace)
    (a : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        ((n + m : ℕ) : ℤ))))).val.obj (op U) :=
  (twistedPowerAddIso X L H n m).hom.val.app (op U)
    (tensorSectionAtOpen X L
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L (n : ℤ))))) U m a
      ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
        (terminal.from U).op (sectionPower X L s m)))

/-- The definitions `tensorSectionAtOpen` and `tensorSectionsAt` of the product of two sections
agree. -/
private theorem tensorSectionAtOpen_eq_tensorSectionsAt
    (A : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (U : Opens X.toRingedSpace) (m : ℕ) (t : A.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (m : ℤ)).val.obj (op U)) :
    tensorSectionAtOpen X L A U m t q =
      tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U) A
        (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) t q :=
  rfl

/-- Multiplication by a power of `s` commutes with restriction. -/
private theorem twistSectionByPower_res (s : L.sections) (n m : ℕ)
    {U V : Opens X.toRingedSpace} (hVU : V ≤ U)
    (a : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        (n : ℤ))))).val.obj (op U)) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L
        ((n + m : ℕ) : ℤ))))).val.map (homOfLE hVU).op
        (twistSectionByPower X L H s n m U a) =
      twistSectionByPower X L H s n m V
        (((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X) L
            (n : ℤ))))).val.map (homOfLE hVU).op a) := by
  have hq := res_terminal_comp X
    (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) hVU
    (sectionPower X L s m)
  have hres := tensorSectionAtOpen_res X L
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X) L (n : ℤ))))) m hVU a
    ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
      (terminal.from U).op (sectionPower X L s m))
  unfold twistSectionByPower
  refine Eq.trans (PresheafOfModules.naturality_apply
    (twistedPowerAddIso X L H n m).hom.val (homOfLE hVU).op
    (tensorSectionAtOpen X L
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X) L (n : ℤ))))) U m a
      ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)).val.map
        (terminal.from U).op (sectionPower X L s m)))).symm ?_
  rw [hres, hq]

/-- The product of `t ⊗ q` and `s ^ m` is the tensor of `t` and the product of `q` and `s ^ m`. -/
private theorem twistSectionByPower_tensorSectionAtOpen (s : L.sections) (n m : ℕ)
    (U : Opens X.toRingedSpace) (t : H.val.obj (op U))
    (q : (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
      (n : ℤ)).val.obj (op U)) :
    twistSectionByPower X L H s n m U (tensorSectionAtOpen X L H U n t q) =
      tensorSectionAtOpen X L H U (n + m) t
        (((sectionRingMulIso X L n m).hom.val.app (op U)).hom
          (tensorSectionsAt (sectionSiteRing X) (sectionSiteSheaf X) (op U)
            (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
            (TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (m : ℤ)) q
            ((TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L
              (m : ℤ)).val.map (terminal.from U).op (sectionPower X L s m)))) := by
  unfold twistSectionByPower twistedPowerAddIso
  simp only [tensorSectionAtOpen_eq_tensorSectionsAt, Iso.trans_hom, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [tensorSections_associatorAt]
  exact tensorSections_tensorProductIsoAt _ _ _ _ _ _ _ _ _ _ _

/-- Two sections of `H ⊗ L^{⊗ n}` over a quasi-compact open `W` that agree on `W ∩ X_s` agree after
multiplication by every sufficiently large power of `s`. -/
def HasTwistedCompactAnnihilation (s : L.sections) : Prop :=
  ∀ W : Opens X.toRingedSpace, IsCompact (W : Set X) → ∀ (n : ℕ)
    (a b : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
        L (n : ℤ))))).val.obj (op W)),
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
          L (n : ℤ))))).val.map
        (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op a =
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (H)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X)
          L (n : ℤ))))).val.map
        (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op b →
    ∃ k : ℕ, ∀ N : ℕ, k ≤ N →
      twistSectionByPower X L H s n N W a = twistSectionByPower X L H s n N W b

section ChartAnnihilation

attribute [local instance] moduleOfSections

/-- If `g` generates `L` over `U`, then `s = r • g` on `U` for a function `r`, and `U ∩ X_s` is the
basic open of `r`. -/
private lemma exists_scalar_section_inf_eq_basicOpen (s : L.sections)
    {U : Opens X.toRingedSpace} (g : GeneratorSections X.toRingedSpace L U) :
    ∃ r : (sectionSiteRing X).obj (op U),
      s.eval (op U) = r • g.val ∧ U ⊓ nonvanishingOpen L s = X.basicOpen r := by
  have hbij := g.property U le_rfl
  rw [generator_restrict_self L U g] at hbij
  obtain ⟨r, hr⟩ := hbij.surjective (s.eval (op U))
  refine ⟨r, hr.symm, le_antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)⟩
  · exact (isUnit_ringGerm_iff_mem_basicOpen r z hz.1).mp
      ((mem_nonvanishingLocus_iff_isUnit_ringGerm L s g r hr.symm z hz.1).mp hz.2)
  · exact ⟨X.basicOpen_le r hz,
      (mem_nonvanishingLocus_iff_isUnit_ringGerm L s g r hr.symm z
        (X.basicOpen_le r hz)).mpr
        ((isUnit_ringGerm_iff_mem_basicOpen r z (X.basicOpen_le r hz)).mpr hz)⟩

/-- If `r ^ e` kills `u - v`, then `r ^ N • u = r ^ N • v` for `N ≥ e`. -/
private theorem smul_pow_eq_of_pow_smul_sub_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (u v : M) (e : ℕ) (h : r ^ e • (u - v) = 0) (N : ℕ) (hN : e ≤ N) :
    r ^ N • u = r ^ N • v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h1 : r ^ e • u = r ^ e • v := sub_eq_zero.mp ((smul_sub (r ^ e) u v).symm.trans h)
  rw [show r ^ (e + k) = r ^ k * r ^ e by rw [← pow_add, Nat.add_comm], mul_smul, mul_smul, h1]

/-- Let `F` be quasi-coherent. If two sections of `F ⊗ L^{⊗ n}` over an open `W` agree on `W ∩ X_s`,
then near every point of `W` they agree after multiplication by every sufficiently large power of
`s`. -/
private theorem exists_pow_twistSectionByPower_restrict_eq [F.IsQuasicoherent] (s : L.sections)
    (n : ℕ) (W : Opens X.toRingedSpace)
    (a b : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
        L (n : ℤ))))).val.obj (op W))
    (hab : ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
        Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
        ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
        (sectionSiteSheaf X)
            L (n : ℤ))))).val.map
          (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op a =
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X)
            L (n : ℤ))))).val.map
          (homOfLE (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W)).op b)
    (x : X) (hx : x ∈ W) :
    ∃ (V : Opens X.toRingedSpace) (hVW : V ≤ W) (e : ℕ), x ∈ V ∧ ∀ N : ℕ, e ≤ N →
      ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
          Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
          ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
          (sectionSiteSheaf X)
            L ((n + N : ℕ) : ℤ))))).val.map (homOfLE hVW).op
          (twistSectionByPower X L F s n N W a) =
        ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing X),
            Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
            ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
            (sectionSiteSheaf X)
            L ((n + N : ℕ) : ℤ))))).val.map (homOfLE hVW).op
          (twistSectionByPower X L F s n N W b) := by
  obtain ⟨A, V', r, l, hxA, hAaff, hAW, hAV', hs, hr, ⟨eP⟩⟩ :=
    exists_isAffineOpen_localEquation_and_trivialization X L n s W hx
  have hle : X.basicOpen r ≤ W ⊓ nonvanishingOpen L s :=
    le_inf ((X.basicOpen_le r).trans hAW) hr
  -- restricting to the chart and then to the basic open of `r` is restricting through `W ⊓ X_s`
  have hzero := map_basicOpen_map_sub_eq_zero X _ hAW
    (inf_le_left : W ⊓ nonvanishingOpen L s ≤ W) r hle a b hab
  obtain ⟨e, he⟩ := exists_pow_smul_tensorSection_eq_zero (A := F)
    (P := TensorPower.tensorPower (sectionSiteRing X) (sectionSiteSheaf X) L (n : ℤ))
    hAaff hAV' eP r _ hzero
  refine ⟨A, hAW, e, hxA, fun N hN ↦ ?_⟩
  have hsmul := smul_pow_eq_of_pow_smul_sub_eq_zero r _ _ e he N hN
  obtain ⟨q, hq⟩ := sectionPower_restrict_dvd_smul X L s A r l hs N
  rw [twistSectionByPower_res X L F s n N hAW a, twistSectionByPower_res X L F s n N hAW b]
  unfold twistSectionByPower
  rw [tensorSectionAtOpen_map_terminal_sectionPower X L _ s N r q hq,
    tensorSectionAtOpen_map_terminal_sectionPower X L _ s N r q hq, hsmul]

/-- Let `F` be quasi-coherent. Two sections of `F ⊗ L^{⊗ n}` over a quasi-compact open `W` that
agree on `W ∩ X_s` agree after multiplication by every sufficiently large power of `s`. -/
theorem hasTwistedCompactAnnihilation [F.IsQuasicoherent] (s : L.sections) :
    HasTwistedCompactAnnihilation X L F s := by
  classical
  intro W hW n a b hab
  choose VV hVV ee hmemV hresV using fun (x : X) (hx : x ∈ W) ↦
    exists_pow_twistSectionByPower_restrict_eq X L F s n W a b hab x hx
  obtain ⟨σ, hσ⟩ := hW.elim_finite_subcover
    (fun i : {y : X // y ∈ W} ↦ (VV i.1 i.2 : Set X))
    (fun i ↦ (VV i.1 i.2).isOpen)
    (fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, hmemV z hz⟩)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i : {i : {y : X // y ∈ W} // i ∈ σ} ↦ ee i.1.1 i.1.2
  refine ⟨k, fun N hN ↦ ?_⟩
  refine sections_eq_of_open_cover X ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(sectionSiteRing
      X), Presheaf.isSheaf_of_isSheaf_comp _ ((sectionSiteRing X)) (forget₂ CommRingCat RingCat)
      ((sectionSiteSheaf X))⟩).obj (F)).obj ((TensorPower.tensorPower (sectionSiteRing X)
      (sectionSiteSheaf X)
      L ((n + N : ℕ) : ℤ))))) W
    (fun i : {i : {y : X // y ∈ W} // i ∈ σ} ↦ VV i.1.1 i.1.2)
    (fun i ↦ hVV i.1.1 i.1.2) (fun z hz ↦ ?_) _ _ (fun i ↦ ?_)
  · obtain ⟨i, hiσ, hzi⟩ : ∃ i ∈ σ, z ∈ VV i.1 i.2 := by simpa using hσ hz
    exact ⟨⟨i, hiσ⟩, hzi⟩
  · exact hresV i.1.1 i.1.2 N ((hk i).trans hN)

end ChartAnnihilation

end GradedSectionLocalization

end DCAG.SheafOfModules
