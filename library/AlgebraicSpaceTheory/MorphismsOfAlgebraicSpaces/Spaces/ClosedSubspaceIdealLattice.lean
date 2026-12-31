/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedSubspaceIdealLattice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Preliminaries.ModulesOnSites.Sheaf.SubmoduleKer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional

/-!
# The ideals of the union and the intersection of closed subspaces

## Main definitions

* `AlgebraicGeometry.Space.sumProjection`: the projection of a module to its quotient by the sum of
  two submodules.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_sup`: the sum of two quasi-coherent submodules of a
  quasi-coherent module is quasi-coherent.
* `AlgebraicGeometry.Space.definingIdealSheaf_schemeTheoreticUnion`: the ideal sheaf of the
  scheme-theoretic union of two closed subspaces is the intersection of their ideal sheaves.
* `AlgebraicGeometry.Space.definingIdealSheaf_schemeTheoreticIntersection`: the ideal sheaf of the
  scheme-theoretic intersection of two closed subspaces is the sum of their ideal sheaves.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 0CYZ](https://stacks.math.columbia.edu/tag/0CYZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-! ### Sums of submodules -/

section Lattice

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    {M N : Modules.{u, u} B S hS F hF}

/-- A submodule is contained in the kernel of a morphism if and only if its inclusion followed by
the morphism is zero. -/
theorem le_ker_iff_ι_comp_eq_zero (P : M.Submodule) (f : M ⟶ N) :
    P ≤ SheafOfModules.Submodule.ker f ↔ P.ι ≫ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h A x hx ↦ (SheafOfModules.Submodule.mem_ker f A x).2 ?_⟩
  · ext A x
    exact h A x.2
  · exact congrArg (fun g : P.toSheafOfModules ⟶ N ↦ PresheafOfModules.Hom.app g.val A ⟨x, hx⟩) h

/-- A submodule is contained in the kernel of the projection to the quotient by it. -/
theorem le_ker_cokernel_π_ι (P : M.Submodule) :
    P ≤ SheafOfModules.Submodule.ker (cokernel.π P.ι) :=
  (le_ker_iff_ι_comp_eq_zero B S hS F hF P _).2 (cokernel.condition P.ι)

/-- A submodule is the kernel of the projection to the quotient by it. -/
theorem ker_cokernel_π_ι (P : M.Submodule) :
    SheafOfModules.Submodule.ker (cokernel.π P.ι) = P := by
  let : Abelian (Modules.{u, u} B S hS F hF) := SheafOfModules.instAbelian _
  refine le_antisymm (fun A x hx ↦ ?_) (le_ker_cokernel_π_ι B S hS F hF P)
  have hzero : (SheafOfModules.Submodule.ker (cokernel.π P.ι)).ι ≫ cokernel.π P.ι = 0 :=
    SheafOfModules.Submodule.ker_ι_comp _
  have hval : PresheafOfModules.Hom.app
      (Abelian.monoLift P.ι ((SheafOfModules.Submodule.ker (cokernel.π P.ι)).ι) hzero ≫ P.ι).val
      A (⟨x, hx⟩ : (SheafOfModules.Submodule.ker (cokernel.π P.ι)).toSheafOfModules.val.obj A) =
        x :=
    congrArg (fun g : (SheafOfModules.Submodule.ker (cokernel.π P.ι)).toSheafOfModules ⟶ M ↦
      PresheafOfModules.Hom.app g.val A ⟨x, hx⟩) (Abelian.monoLift_comp P.ι _ hzero)
  exact hval ▸ (PresheafOfModules.Hom.app
    (Abelian.monoLift P.ι ((SheafOfModules.Submodule.ker (cokernel.π P.ι)).ι) hzero).val
    A ⟨x, hx⟩).2

/-- The projection of a module to its quotient by the sum of two submodules, first to the quotient
by $N_1$ and then to its quotient by the image of $N_2$. -/
def sumProjection (N₁ N₂ : M.Submodule) :
    M ⟶ cokernel (N₂.ι ≫ cokernel.π N₁.ι) :=
  cokernel.π N₁.ι ≫ cokernel.π (N₂.ι ≫ cokernel.π N₁.ι)

/-- The sum of two submodules is the kernel of the projection to the quotient by it. -/
theorem sup_eq_ker_sumProjection (N₁ N₂ : M.Submodule) :
    N₁ ⊔ N₂ = SheafOfModules.Submodule.ker (sumProjection B S hS F hF N₁ N₂) := by
  have h₁ : N₁ ≤ SheafOfModules.Submodule.ker (sumProjection B S hS F hF N₁ N₂) := by
    refine (le_ker_iff_ι_comp_eq_zero B S hS F hF _ _).2 ?_
    rw [sumProjection, ← Category.assoc, cokernel.condition, zero_comp]
  have h₂ : N₂ ≤ SheafOfModules.Submodule.ker (sumProjection B S hS F hF N₁ N₂) := by
    refine (le_ker_iff_ι_comp_eq_zero B S hS F hF _ _).2 ?_
    rw [sumProjection, ← Category.assoc, cokernel.condition]
  refine le_antisymm (sup_le h₁ h₂) ?_
  have hd : ∀ P ≤ N₁ ⊔ N₂, P.ι ≫ cokernel.π (N₁ ⊔ N₂).ι = 0 := fun P hP ↦
    (le_ker_iff_ι_comp_eq_zero B S hS F hF _ _).1 (hP.trans (le_ker_cokernel_π_ι B S hS F hF _))
  have hd₁ := hd N₁ le_sup_left
  have hd₂ : (N₂.ι ≫ cokernel.π N₁.ι) ≫
      cokernel.desc N₁.ι (cokernel.π (N₁ ⊔ N₂).ι) hd₁ = 0 := by
    rw [Category.assoc, cokernel.π_desc]
    exact hd N₂ le_sup_right
  have hfac : sumProjection B S hS F hF N₁ N₂ ≫
      cokernel.desc (N₂.ι ≫ cokernel.π N₁.ι)
        (cokernel.desc N₁.ι (cokernel.π (N₁ ⊔ N₂).ι) hd₁) hd₂ =
      cokernel.π (N₁ ⊔ N₂).ι := by
    rw [sumProjection, Category.assoc, cokernel.π_desc, cokernel.π_desc]
  rw [← ker_cokernel_π_ι B S hS F hF (N₁ ⊔ N₂), ← hfac]
  refine (le_ker_iff_ι_comp_eq_zero B S hS F hF _ _).2 ?_
  rw [← Category.assoc, SheafOfModules.Submodule.ker_ι_comp, zero_comp]

/-- The sum of two quasi-coherent submodules of a quasi-coherent module is quasi-coherent. -/
theorem isQuasicoherentOnSite_sup (hM : M.IsQuasicoherentOnSite) (N₁ N₂ : M.Submodule)
    (h₁ : N₁.toSheafOfModules.IsQuasicoherentOnSite)
    (h₂ : N₂.toSheafOfModules.IsQuasicoherentOnSite) :
    (N₁ ⊔ N₂).toSheafOfModules.IsQuasicoherentOnSite := by
  have := isClosedUnderKernels_quasicoherentSheaves_schemeUniverse B S hS F hF
  have := isClosedUnderCokernels_quasicoherentSheaves B S hS F hF
  let Q := SheafOfModules.isQuasicoherentOnSite
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
  have hc₁ : (cokernel N₁.ι).IsQuasicoherentOnSite := ObjectProperty.prop_cokernel Q N₁.ι h₁ hM
  have hQ : (cokernel (N₂.ι ≫ cokernel.π N₁.ι)).IsQuasicoherentOnSite :=
    ObjectProperty.prop_cokernel Q (N₂.ι ≫ cokernel.π N₁.ι) h₂ hc₁
  rw [sup_eq_ker_sumProjection B S hS F hF]
  exact ObjectProperty.prop_of_isLimit_kernelFork Q
    (SheafOfModules.Submodule.isLimitKernelFork (sumProjection B S hS F hF N₁ N₂)) hM hQ

end Lattice

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable (X : AlgebraicSpaces B S hS)

/-- The sum of two quasi-coherent sheaves of ideals is quasi-coherent. -/
theorem isQuasicoherentOnSite_idealSup
    (I₁ I₂ : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (h₁ : I₁.toSheafOfModules.IsQuasicoherentOnSite)
    (h₂ : I₂.toSheafOfModules.IsQuasicoherentOnSite) :
    (I₁ ⊔ I₂).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_sup B S hS X.1 X.2
    (SheafOfModules.isQuasicoherentOnSite_unit (structureRingSheaf B S hS X)) I₁ I₂ h₁ h₂

/-! ### The union and the intersection -/

variable (Y Z : ClosedSubspaces B S hS X.1)

/-- The ideal sheaf of the scheme-theoretic union of two closed subspaces is the intersection of
their ideal sheaves. -/
@[stacks 0CYZ "the defining ideal of the scheme-theoretic union is the meet of the two defining \
  ideals"]
theorem definingIdealSheaf_schemeTheoreticUnion :
    definingIdealSheaf B S hS X (schemeTheoreticUnion B S hS X.1 X.2 Y Z) =
      definingIdealSheaf B S hS X Y ⊓ definingIdealSheaf B S hS X Z := by
  refine le_antisymm (le_inf
    (definingIdealSheaf_antitone B S hS X Y _ (le_schemeTheoreticUnion_left B S hS X.2 Y Z))
    (definingIdealSheaf_antitone B S hS X Z _ (le_schemeTheoreticUnion_right B S hS X.2 Y Z))) ?_
  obtain ⟨W, hW⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X
    (definingIdealSheaf B S hS X Y ⊓ definingIdealSheaf B S hS X Z)
    (isQuasicoherentOnSite_idealInf B S hS X _ _
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Y)
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Z))
  have hYW : Y.1 ≤ W.1 :=
    le_of_definingIdealSheaf_le B S hS X Y W (hW.le.trans inf_le_left)
  have hZW : Z.1 ≤ W.1 :=
    le_of_definingIdealSheaf_le B S hS X Z W (hW.le.trans inf_le_right)
  have hle : (schemeTheoreticUnion B S hS X.1 X.2 Y Z).1 ≤ W.1 :=
    sInf_le ⟨W.2, hYW, hZW⟩
  exact hW ▸ definingIdealSheaf_antitone B S hS X _ W hle

/-- The ideal sheaf of the scheme-theoretic intersection of two closed subspaces is the sum of their
ideal sheaves. -/
@[stacks 0CYZ "the defining ideal of the scheme-theoretic intersection is the sum of the two \
  defining ideals"]
theorem definingIdealSheaf_schemeTheoreticIntersection :
    definingIdealSheaf B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 Y Z) =
      definingIdealSheaf B S hS X Y ⊔ definingIdealSheaf B S hS X Z := by
  refine le_antisymm ?_ (sup_le
    (definingIdealSheaf_antitone B S hS X _ Y (inf_le_left : Y.1 ⊓ Z.1 ≤ Y.1))
    (definingIdealSheaf_antitone B S hS X _ Z (inf_le_right : Y.1 ⊓ Z.1 ≤ Z.1)))
  obtain ⟨W, hW⟩ := exists_definingIdealSheaf_eq_of_isQuasicoherentOnSite B S hS X
    (definingIdealSheaf B S hS X Y ⊔ definingIdealSheaf B S hS X Z)
    (isQuasicoherentOnSite_idealSup B S hS X _ _
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Y)
      (isQuasicoherentOnSite_definingIdealSheaf B S hS X Z))
  have hWY : W.1 ≤ Y.1 :=
    le_of_definingIdealSheaf_le B S hS X W Y (le_sup_left.trans hW.ge)
  have hWZ : W.1 ≤ Z.1 :=
    le_of_definingIdealSheaf_le B S hS X W Z (le_sup_right.trans hW.ge)
  exact hW ▸ definingIdealSheaf_antitone B S hS X W
    (schemeTheoreticIntersection B S hS X.1 X.2 Y Z) (le_inf hWY hWZ)

end AlgebraicGeometry.Space

end
