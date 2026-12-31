/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/PairChartNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullyFaithful

/-!
# Restriction maps of modules on the small étale site

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect₂Inv`: the section of an iterated pullback
  along étale morphisms given by a section of the module.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.val_map_injective_of_isIso`: the restriction along
  an isomorphism of charts is injective.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleForm_val_app_restrict`: the étale form of a
  morphism of pullbacks commutes with restriction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {C D : AlgebraicSpaces B S hS}

/-- Restricting a section along an invertible morphism of charts and back leaves it unchanged. -/
theorem val_map_inv_val_map (A : AlgebraicSpaces B S hS) (M : Modules.{u, u} B S hS A.1 A.2)
    {U₁ U₂ : SmallEtale B S hS A.1} (c : U₁ ⟶ U₂) [IsIso c] (t : M.val.obj (.op U₂)) :
    M.val.map (inv c).op (M.val.map c.op t) = t := by
  rw [val_map_comp, IsIso.inv_hom_id]
  simp only [op_id]
  exact CategoryTheory.congr_fun (M.val.map_id (.op U₂)) t

/-- Restriction of sections along an invertible morphism of charts is injective. -/
theorem val_map_injective_of_isIso (A : AlgebraicSpaces B S hS)
    (M : Modules.{u, u} B S hS A.1 A.2) {U₁ U₂ : SmallEtale B S hS A.1} (c : U₁ ⟶ U₂)
    [IsIso c] {t t' : M.val.obj (.op U₂)}
    (h : M.val.map c.op t = M.val.map c.op t') : t = t' :=
  ((val_map_inv_val_map B S hS A M c t).symm.trans
      (congrArg (fun z ↦ M.val.map (inv c).op z) h)).trans
    (val_map_inv_val_map B S hS A M c t')

/-- Restricting a section of the étale restriction of a module along a morphism of charts of the
source is restricting it along the induced morphism of charts of the target. -/
theorem etaleModulePullback_val_map_apply (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C.1 C.2) {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U)
    (t : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U))) :
    ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.map c.op t =
      M.val.map ((smallEtalePostcomp B S hS g hg).map c).op t :=
  rfl

/-- The étale form of a morphism of inverse images commutes, on sections, with restriction along a
morphism of charts of the source. -/
theorem etaleForm_val_app_restrict (g : D ⟶ C) (hg : IsEtale B S hS g.hom)
    {M N : Modules.{u, u} B S hS C.1 C.2}
    (w : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    {U U' : SmallEtale B S hS D.1} (c : U' ⟶ U)
    (t : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U))) :
    (etaleForm B S hS g hg w).val.app (.op U')
        (M.val.map ((smallEtalePostcomp B S hS g hg).map c).op t) =
      N.val.map ((smallEtalePostcomp B S hS g hg).map c).op
        ((etaleForm B S hS g hg w).val.app (.op U) t) := by
  rw [← etaleModulePullback_val_map_apply B S hS g hg M c t,
    ← etaleModulePullback_val_map_apply B S hS g hg N c
      ((etaleForm B S hS g hg w).val.app (.op U) t)]
  exact val_app_restrict B S hS (etaleForm B S hS g hg w) c t

/-- The reading of a section of an iterated inverse image along two étale morphisms, over the twice
composed chart, inverted. -/
def etaleSect₂Inv {P Q A : AlgebraicSpaces B S hS} (c : P ⟶ Q) (hc : IsEtale B S hS c.hom)
    (g : Q ⟶ A) (hg : IsEtale B S hS g.hom) (M : Modules.{u, u} B S hS A.1 A.2)
    (U : SmallEtale B S hS P.1)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj
      ((smallEtalePostcomp B S hS c hc).obj U)))) :
    ((modulePullback B S hS c).obj ((modulePullback B S hS g).obj M)).val.obj (.op U) :=
  etaleSectInv B S hS c hc ((modulePullback B S hS g).obj M) U
    (etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s)

/-- Reading a section of an iterated inverse image back and reading it again is the identity. -/
theorem etaleSect₂_etaleSect₂Inv {P Q A : AlgebraicSpaces B S hS} (c : P ⟶ Q)
    (hc : IsEtale B S hS c.hom) (g : Q ⟶ A) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj
      ((smallEtalePostcomp B S hS c hc).obj U)))) :
    etaleSect₂ B S hS c hc g hg M U (etaleSect₂Inv B S hS c hc g hg M U s) = s :=
  (congrArg (etaleSect B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U))
      (etaleSect_etaleSectInv B S hS c hc ((modulePullback B S hS g).obj M) U
        (etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s))).trans
    (etaleSect_etaleSectInv B S hS g hg M ((smallEtalePostcomp B S hS c hc).obj U) s)

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X) (hf : ∀ i, IsEtale B S hS (f i).hom)

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
