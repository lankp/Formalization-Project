/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/Exactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.CohomologyOfSchemes.EulerCharVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Twisting is exact

## Main definitions

* `DCAG.SheafOfModules.Invertible.twistListFunctor`: the tensor product with powers of invertible
  sheaves, along a list of indices.
* `AlgebraicGeometry.twistedSheafFunctor`: twisting by a fixed exponent vector.
* `AlgebraicGeometry.twistedSheafTensorIso`: twisting commutes with the tensor product with `𝓛ᵢ`.

## Main results

* `DCAG.SheafOfModules.Invertible.twistListFunctor_isEquivalence`: twisting is an equivalence of
  categories.
* `AlgebraicGeometry.shortExact_map_twistedSheafFunctor`: it is exact.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_add_of_shortExact`: the Euler characteristic
  of twists is additive in short exact sequences.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_update_eq`: an exponent raised by one is a
  tensor product with `𝓛ᵢ`.
* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_update_sub_eq_of_differenceSequences`: the
  first difference from two exact sequences with a common first term.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 08AA](https://stacks.math.columbia.edu/tag/08AA)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 02OZ](https://stacks.math.columbia.edu/tag/02OZ)
* [Stacks Project, Tag 02P2](https://stacks.math.columbia.edu/tag/02P2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification

universe v u w

namespace DCAG.SheafOfModules.Invertible

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  {r : ℕ} (L : Fin r → SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf
    O hO))
  [∀ i, DCAG.SheafOfModules.IsInvertible O hO (L i)]

/-- One step of the twisting fold: tensoring on the right by `𝓛_i^{⊗ e i}`. -/
noncomputable abbrev twistStepFunctor (e : Fin r → ℤ) (i : Fin r) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp J O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      (DCAG.SheafOfModules.TensorPower.tensorPower O hO (L i) (e i))

/-- A tensor power of an invertible sheaf of modules is invertible, and tensoring by an
invertible sheaf of modules is an equivalence, so each step of the fold is an equivalence. -/
noncomputable instance twistStepFunctor_isEquivalence (e : Fin r → ℤ) (i : Fin r) :
    (twistStepFunctor O hO L e i).IsEquivalence :=
  have : DCAG.SheafOfModules.IsInvertible O hO
    (DCAG.SheafOfModules.TensorPower.tensorPower O hO (L i) (e i)) :=
    DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower O hO (L i) (e i)
  DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor O hO
    (DCAG.SheafOfModules.TensorPower.tensorPower O hO (L i) (e i))

/-- The twisting fold along a list of indices, started from an arbitrary endofunctor. -/
noncomputable def twistListFunctorFrom (e : Fin r → ℤ) (l : List (Fin r))
    (G : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  l.foldl (fun G i ↦ G ⋙ twistStepFunctor O hO L e i) G

/-- A fold of equivalences, started from an equivalence, is an equivalence. -/
noncomputable instance twistListFunctorFrom_isEquivalence (e : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (G : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
        SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
          [G.IsEquivalence],
      (twistListFunctorFrom O hO L e l G).IsEquivalence := by
  intro l
  induction l with
  | nil => exact fun _ _ ↦ ‹_›
  | cons i t ih => exact fun G _ ↦ ih (G ⋙ twistStepFunctor O hO L e i)

/-- The twisting fold along a list of indices, as an endofunctor. -/
noncomputable def twistListFunctor (e : Fin r → ℤ) (l : List (Fin r)) :
    SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
      SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) :=
  twistListFunctorFrom O hO L e l (Functor.id _)

/-- The twisting fold is an equivalence of categories. -/
noncomputable instance twistListFunctor_isEquivalence (e : Fin r → ℤ) (l : List (Fin r)) :
    (twistListFunctor O hO L e l).IsEquivalence :=
  twistListFunctorFrom_isEquivalence O hO L e l (Functor.id _)

/-- The composite of the functors `- ⊗ 𝓛_i^{⊗ n_i}` over a list acts on objects as the iterated
tensor product. -/
theorem twistListFunctorFrom_obj (e : Fin r → ℤ) :
    ∀ (l : List (Fin r)) (G : SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO) ⥤
        SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
      (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)),
      (twistListFunctorFrom O hO L e l G).obj M
        = l.foldl (fun M i ↦ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O,
            Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (M)).obj
            ((DCAG.SheafOfModules.TensorPower.tensorPower O hO (L i) (e i))))) (G.obj M) := by
  intro l
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i t ih => exact fun G M ↦ ih (G ⋙ twistStepFunctor O hO L e i) M

/-- The twisting endofunctor acts on objects as the twisting fold. -/
theorem twistListFunctor_obj (e : Fin r → ℤ) (l : List (Fin r))
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) :
    (twistListFunctor O hO L e l).obj M
      = l.foldl (fun M i ↦ (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨O,
          Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj (M)).obj
          ((DCAG.SheafOfModules.TensorPower.tensorPower O hO (L i) (e i))))) M :=
  twistListFunctorFrom_obj O hO L e l (Functor.id _) M

end DCAG.SheafOfModules.Invertible

namespace AlgebraicGeometry

open DCAG.SheafOfModules.Invertible

variable {X : Scheme.{u}} {r : ℕ} (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- Twisting by a fixed exponent vector, as an endofunctor of `X.Modules`. -/
noncomputable def twistedSheafFunctor (n : Fin r → ℤ) : X.Modules ⥤ X.Modules :=
  twistListFunctor X.presheaf X.ringCatSheaf.2 L n (List.finRange r)

/-- The twisting endofunctor computes the twisted sheaf. -/
theorem twistedSheafFunctor_obj (n : Fin r → ℤ) (M : X.Modules) :
    (twistedSheafFunctor L n).obj M = twistedSheaf M L n :=
  twistListFunctor_obj X.presheaf X.ringCatSheaf.2 L n (List.finRange r) M

/-- Twisting is an equivalence of categories. -/
noncomputable instance twistedSheafFunctor_isEquivalence (n : Fin r → ℤ) :
    (twistedSheafFunctor L n).IsEquivalence :=
  twistListFunctor_isEquivalence X.presheaf X.ringCatSheaf.2 L n (List.finRange r)

/-- The value of the twisting functor is the twisted sheaf. -/
noncomputable def twistedSheafFunctorObjIso (n : Fin r → ℤ) (M : X.Modules) :
    (twistedSheafFunctor L n).obj M ≅ twistedSheaf M L n :=
  eqToIso (twistedSheafFunctor_obj L n M)

/-- Twisting by integer powers of invertible sheaves of modules carries a short exact sequence to a
short exact sequence. -/
theorem shortExact_map_twistedSheafFunctor {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (n : Fin r → ℤ) : (S.map (twistedSheafFunctor L n)).ShortExact :=
  hS.map_of_exact (twistedSheafFunctor L n)

/-- Coherence of `ℱ ⊗ 𝓛_i`, from coherence of `ℱ`, with the coherence taken as an explicit
argument rather than an instance. -/
theorem isCoherent_tensorSheaf_invertible (G : X.Modules) (hG : SheafOfModules.IsCoherent G)
    (i : Fin r) :
    ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
        (X.presheaf) (forget₂ CommRingCat RingCat) (X.ringCatSheaf.2)⟩).obj (G)).obj ((L i))) :
        X.Modules).IsCoherent :=
  have := hG
  SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X G (L i)

/-- Twisting a sheaf already tensored by `𝓛_i` is the twist tensored by `𝓛_i`: the index `i`
is not twisted by the fold, so it passes through it. -/
noncomputable def twistedSheafTensorIso (G : X.Modules) (n : Fin r → ℤ) (i : Fin r) :
    twistedSheaf ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj (G)).obj ((L i)))) L n ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
          (X.presheaf) (forget₂ CommRingCat RingCat) (X.ringCatSheaf.2)⟩).obj
          ((twistedSheaf G L n))).obj ((L i))) :=
  twistListTensorIso L n (List.finRange r) G (L i)

section EulerCharacteristic

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {r : ℕ}
  (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The Euler characteristic of the twists of a short exact sequence of coherent sheaves is
additive. -/
@[ega "III 2.5.2" "special case", ega "III 7.9.6" "special case"]
theorem eulerCharacteristic_twistedSheaf_add_of_shortExact [IsProper f]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h1 : SheafOfModules.IsCoherent S.X₁) (h2 : SheafOfModules.IsCoherent S.X₂)
    (h3 : SheafOfModules.IsCoherent S.X₃) (n : Fin r → ℤ) :
    @eulerCharacteristic k _ X f _ (twistedSheaf S.X₂ L n)
        (@twistedSheaf_isCoherent X r S.X₂ L _ h2 n)
      = @eulerCharacteristic k _ X f _ (twistedSheaf S.X₁ L n)
          (@twistedSheaf_isCoherent X r S.X₁ L _ h1 n)
        + @eulerCharacteristic k _ X f _ (twistedSheaf S.X₃ L n)
          (@twistedSheaf_isCoherent X r S.X₃ L _ h3 n) := by
  set T := S.map (twistedSheafFunctor L n)
  have c : ∀ {M : X.Modules}, SheafOfModules.IsCoherent M →
      SheafOfModules.IsCoherent ((twistedSheafFunctor L n).obj M) := fun {M} h ↦ by
    rw [twistedSheafFunctor_obj]
    exact @twistedSheaf_isCoherent X r M L _ h n
  have c1 : SheafOfModules.IsCoherent T.X₁ := c h1
  have c2 : SheafOfModules.IsCoherent T.X₂ := c h2
  have c3 : SheafOfModules.IsCoherent T.X₃ := c h3
  have hadd := eulerCharacteristic_add_of_shortExact_of_finiteDimensional k f
    (shortExact_map_twistedSheafFunctor L hS n)
    (fun m ↦ finiteDimensional_cohomologyOverField_of_isProper k f T.X₁ m)
    (fun m ↦ finiteDimensional_cohomologyOverField_of_isProper k f T.X₃ m)
  rwa [@eulerCharacteristic_eq_of_iso k _ X f _ _ _ c2
      (@twistedSheaf_isCoherent X r S.X₂ L _ h2 n) (twistedSheafFunctorObjIso L n S.X₂),
    @eulerCharacteristic_eq_of_iso k _ X f _ _ _ c1
      (@twistedSheaf_isCoherent X r S.X₁ L _ h1 n) (twistedSheafFunctorObjIso L n S.X₁),
    @eulerCharacteristic_eq_of_iso k _ X f _ _ _ c3
      (@twistedSheaf_isCoherent X r S.X₃ L _ h3 n) (twistedSheafFunctorObjIso L n S.X₃)] at hadd

/-- The Euler characteristic of a twist is an invariant of the isomorphism class of the sheaf
being twisted. -/
theorem eulerCharacteristic_twistedSheaf_eq_of_iso [IsProper f] {M N : X.Modules}
    (hM : SheafOfModules.IsCoherent M) (hN : SheafOfModules.IsCoherent N) (e : M ≅ N)
    (n : Fin r → ℤ) :
    @eulerCharacteristic k _ X f _ (twistedSheaf M L n)
        (@twistedSheaf_isCoherent X r M L _ hM n)
      = @eulerCharacteristic k _ X f _ (twistedSheaf N L n)
          (@twistedSheaf_isCoherent X r N L _ hN n) :=
  @eulerCharacteristic_eq_of_iso k _ X f _ _ _
    (@twistedSheaf_isCoherent X r M L _ hM n) (@twistedSheaf_isCoherent X r N L _ hN n)
    (twistedSheafIsoOfIso L e n)

/-- The Euler characteristic of the twist of `ℱ` with the `i`-th exponent raised by one is that of
the twist of `ℱ ⊗ 𝓛_i`. -/
theorem eulerCharacteristic_twistedSheaf_update_eq [IsProper f] (G : X.Modules)
    (hG : SheafOfModules.IsCoherent G) (n : Fin r → ℤ) (i : Fin r) :
    @eulerCharacteristic k _ X f _ (twistedSheaf G L (Function.update n i (n i + 1)))
        (@twistedSheaf_isCoherent X r G L _ hG _)
      = @eulerCharacteristic k _ X f _
          (twistedSheaf ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
              Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
              (X.ringCatSheaf.2)⟩).obj (G)).obj ((L i)))) L n)
          (@twistedSheaf_isCoherent X r _ L _ (isCoherent_tensorSheaf_invertible L G hG i) n) := by
  have h2 : (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
      Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf (forget₂ CommRingCat RingCat)
        X.ringCatSheaf.2⟩).obj (twistedSheaf G L n)).obj (L i) : X.Modules).IsCoherent :=
    isCoherent_tensorSheaf_invertible L (twistedSheaf G L n)
      (@twistedSheaf_isCoherent X r G L _ hG n) i
  have := hG
  rw [eulerCharacteristic_twistedSheaf_update]
  exact (@eulerCharacteristic_eq_of_iso k _ X f _ _ _
    (@twistedSheaf_isCoherent X r _ L _ (isCoherent_tensorSheaf_invertible L G hG i) n) h2
    (twistedSheafTensorIso L G n i)).symm

/-- Given two short exact sequences of coherent sheaves with a common first term, with `𝒢` and `𝒢 ⊗
𝓛ᵢ` in the middle, the first difference in the direction `i` of the twisted Euler characteristics of
`𝒢` is the difference of those of the two third terms. -/
theorem eulerCharacteristic_twistedSheaf_update_sub_eq_of_differenceSequences [IsProper f]
    (G : X.Modules) (hG : SheafOfModules.IsCoherent G) (i : Fin r)
    {S T : ShortComplex X.Modules} (hS : S.ShortExact) (hT : T.ShortExact)
    (cS1 : SheafOfModules.IsCoherent S.X₁) (cS2 : SheafOfModules.IsCoherent S.X₂)
    (cS3 : SheafOfModules.IsCoherent S.X₃) (cT1 : SheafOfModules.IsCoherent T.X₁)
    (cT2 : SheafOfModules.IsCoherent T.X₂) (cT3 : SheafOfModules.IsCoherent T.X₃)
    (eS : S.X₂ ≅ G)
    (eT : T.X₂ ≅ ((((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf,
        Presheaf.isSheaf_of_isSheaf_comp _ (X.presheaf) (forget₂ CommRingCat RingCat)
        (X.ringCatSheaf.2)⟩).obj (G)).obj ((L i))) : X.Modules))
    (e01 : S.X₁ ≅ T.X₁) (n : Fin r → ℤ) :
    (@eulerCharacteristic k _ X f _ (twistedSheaf G L (Function.update n i (n i + 1)))
        (@twistedSheaf_isCoherent X r G L _ hG _) : ℚ)
      - (@eulerCharacteristic k _ X f _ (twistedSheaf G L n)
          (@twistedSheaf_isCoherent X r G L _ hG n) : ℚ)
      = (@eulerCharacteristic k _ X f _ (twistedSheaf T.X₃ L n)
          (@twistedSheaf_isCoherent X r T.X₃ L _ cT3 n) : ℚ)
        - (@eulerCharacteristic k _ X f _ (twistedSheaf S.X₃ L n)
            (@twistedSheaf_isCoherent X r S.X₃ L _ cS3 n) : ℚ) := by
  rw [eulerCharacteristic_twistedSheaf_update_eq k f L G hG n i,
    ← eulerCharacteristic_twistedSheaf_eq_of_iso k f L cT2
      (isCoherent_tensorSheaf_invertible L G hG i) eT n,
    eulerCharacteristic_twistedSheaf_add_of_shortExact k f L hT cT1 cT2 cT3 n,
    ← eulerCharacteristic_twistedSheaf_eq_of_iso k f L cS2 hG eS n,
    eulerCharacteristic_twistedSheaf_add_of_shortExact k f L hS cS1 cS2 cS3 n,
    eulerCharacteristic_twistedSheaf_eq_of_iso k f L cS1 cT1 e01 n]
  push_cast
  ring

end EulerCharacteristic

end AlgebraicGeometry

end
