/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Basic

/-!
# The twisted inverse image of a composite

Let `g : Z ⟶ X` and `f : X ⟶ Y` be morphisms of schemes such that `Rg_*`, `Rf_*` and `R(g ≫ f)_*`
preserve quasi-coherent cohomology and have right adjoints `a_g`, `a_f` and `a_{g ≫ f}` on `D_QCoh`
([Stacks, Tag 0A9E]).  From `R(g ≫ f)_* ≅ Rf_* ∘ Rg_*` one gets `a_{g ≫ f} ≅ a_g ∘ a_f`.

## Main definitions

* `DCAG.Duality.quasiCoherentDerivedPushforwardCompIso`: the isomorphism
  `Rg_* ⋙ Rf_* ≅ R(g ≫ f)_*` on `D_QCoh`.
* `DCAG.Duality.twistedInverseImageCompIso`: the isomorphism `a_{g ≫ f} ≅ a_f ⋙ a_g`.
* `DCAG.Duality.quasiCoherentDerivedPushforwardEquivalenceOfIsIso`: derived direct image along an
  isomorphism as an equivalence.
* `DCAG.Duality.twistedInverseImageIsoOfIsIso`: the twisted inverse image of an isomorphism `e` is
  `R(e⁻¹)_*`.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.Duality

variable {Z X Y : Scheme.{u}} (g : Z ⟶ X) (f : X ⟶ Y)
  (hpushg : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward g).obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushgf : ∀ (K : quasiCoherentDerivedCategory Z) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward (g ≫ f)).obj K.obj)).IsQuasicoherent)

/-- **The isomorphism `Rg_* ⋙ Rf_* ≅ R(g ≫ f)_*`** on `D_QCoh`. -/
def quasiCoherentDerivedPushforwardCompIso :
    quasiCoherentDerivedPushforward g hpushg ⋙ quasiCoherentDerivedPushforward f hpushf ≅
      quasiCoherentDerivedPushforward (g ≫ f) hpushgf :=
  NatIso.ofComponents
    (fun K ↦ ObjectProperty.isoMk _ ((derivedPushforwardCompIso g f).app K.obj))
    fun e ↦ ObjectProperty.hom_ext _ ((derivedPushforwardCompIso g f).hom.naturality e.hom)

/-- The isomorphism `Rg_* ⋙ Rf_* ≅ R(g ≫ f)_*` on `D_QCoh` has the components of the one on
`D(𝒪)`. -/
@[simp]
theorem quasiCoherentDerivedPushforwardCompIso_hom_app_hom (K : quasiCoherentDerivedCategory Z) :
    ((quasiCoherentDerivedPushforwardCompIso g f hpushg hpushf hpushgf).hom.app K).hom =
      (derivedPushforwardCompIso g f).hom.app K.obj :=
  rfl

variable [(quasiCoherentDerivedPushforward g hpushg).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward (g ≫ f) hpushgf).IsLeftAdjoint]

/-- **The twisted inverse image of a composite is the composite of the twisted inverse images**,
`a_{g ≫ f} ≅ a_f ⋙ a_g`.  See also [Stacks, Tag 0ATX]. -/
def twistedInverseImageCompIso :
    twistedInverseImage (g ≫ f) hpushgf ≅
      twistedInverseImage f hpushf ⋙ twistedInverseImage g hpushg :=
  Adjunction.rightAdjointUniq (twistedInverseImageAdjunction (g ≫ f) hpushgf)
    (((twistedInverseImageAdjunction g hpushg).comp
      (twistedInverseImageAdjunction f hpushf)).ofNatIsoLeft
        (quasiCoherentDerivedPushforwardCompIso g f hpushg hpushf hpushgf))

/-! ### Isomorphisms -/

section Iso

variable {X Y : Scheme.{u}}

/-- The derived direct images along equal morphisms are isomorphic on `D_QCoh`. -/
def quasiCoherentDerivedPushforwardCongr {f g : X ⟶ Y} (h : f = g)
    (hf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (hg : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward g).obj K.obj)).IsQuasicoherent) :
    quasiCoherentDerivedPushforward f hf ≅ quasiCoherentDerivedPushforward g hg := by
  subst h
  exact Iso.refl _

variable (e : X ⟶ Y) [IsIso e]
  (hpushe : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward e).obj K.obj)).IsQuasicoherent)
  (hpushinv : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward (inv e)).obj K.obj)).IsQuasicoherent)
  (hidX : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward (𝟙 X)).obj K.obj)).IsQuasicoherent)
  (hidY : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward (𝟙 Y)).obj K.obj)).IsQuasicoherent)

/-- **Derived direct image along an isomorphism `e` is an equivalence on `D_QCoh`**, with
quasi-inverse `R(e⁻¹)_*`. -/
def quasiCoherentDerivedPushforwardEquivalenceOfIsIso :
    quasiCoherentDerivedCategory X ≌ quasiCoherentDerivedCategory Y :=
  have h₁ : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor X.Modules i).obj
        ((derivedPushforward (e ≫ inv e)).obj K.obj)).IsQuasicoherent := by
    rw [IsIso.hom_inv_id]
    exact hidX
  have h₂ : ∀ (K : quasiCoherentDerivedCategory Y) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward (inv e ≫ e)).obj K.obj)).IsQuasicoherent := by
    rw [IsIso.inv_hom_id]
    exact hidY
  CategoryTheory.Equivalence.mk (quasiCoherentDerivedPushforward e hpushe)
    (quasiCoherentDerivedPushforward (inv e) hpushinv)
    ((quasiCoherentDerivedPushforwardIdIso X hidX).symm ≪≫
      quasiCoherentDerivedPushforwardCongr (IsIso.hom_inv_id e).symm hidX h₁ ≪≫
      (quasiCoherentDerivedPushforwardCompIso e (inv e) hpushe hpushinv h₁).symm)
    (quasiCoherentDerivedPushforwardCompIso (inv e) e hpushinv hpushe h₂ ≪≫
      quasiCoherentDerivedPushforwardCongr (IsIso.inv_hom_id e) h₂ hidY ≪≫
      quasiCoherentDerivedPushforwardIdIso Y hidY)

/-- The twisted inverse images along equal morphisms are isomorphic. -/
def twistedInverseImageCongr {f g : X ⟶ Y} (h : f = g)
    (hf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (hg : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward g).obj K.obj)).IsQuasicoherent)
    [(quasiCoherentDerivedPushforward f hf).IsLeftAdjoint]
    [(quasiCoherentDerivedPushforward g hg).IsLeftAdjoint] :
    twistedInverseImage f hf ≅ twistedInverseImage g hg := by
  subst h
  exact Iso.refl _

variable [(quasiCoherentDerivedPushforward e hpushe).IsLeftAdjoint]

/-- **The twisted inverse image of an isomorphism `e` is `R(e⁻¹)_*`.** -/
def twistedInverseImageIsoOfIsIso :
    twistedInverseImage e hpushe ≅ quasiCoherentDerivedPushforward (inv e) hpushinv :=
  Adjunction.rightAdjointUniq (twistedInverseImageAdjunction e hpushe)
    (quasiCoherentDerivedPushforwardEquivalenceOfIsIso e hpushe hpushinv hidX hidY).toAdjunction

end Iso

end DCAG.Duality
