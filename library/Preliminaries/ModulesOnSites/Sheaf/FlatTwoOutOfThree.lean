/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatTwoOutOfThree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatCoverTensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.FlatTensorShortExact
import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Two out of three for flatness of presheaves and sheaves of modules

Let `(C, O)` be a ringed site and let `0 → F₂ → F₁ → F₀ → 0` be a short exact sequence of
presheaves, respectively sheaves, of `O`-modules.  If `F₂` and `F₀` are flat, so is `F₁`; and if
`F₁` and `F₀` are flat, so is `F₂`.

## Main results

* `DCAG.SheafOfModules.FlatTwoOutOfThree.Presheaf.isFlat_left_of_shortExact`:
  **Tag 03EY, part (2) for presheaves.**
* `DCAG.SheafOfModules.FlatTwoOutOfThree.isFlat_left_of_shortExact`:
  **Tag 03EY, part (2) for sheaves.**

Two results of independent interest are proved on the way:

## Implementation notes

Flatness of `F` is exactness of `· ⊗_O F`.  Right exactness of a tensor functor is automatic
(from monoidal closedness for presheaves, from Tag 05NB in the form
`DCAG.SheafOfModules.preservesColimits_sheafTensorObj` for sheaves), so the whole content is
preservation of monomorphisms, and the source's appeal to the snake lemma is the four lemma
`ShortComplex.mono_of_mono_of_mono_of_mono` for part (1) and a single factorization for
part (2).

For a monomorphism `ι : A ⟶ B`, the two rows `Fᵢ ⊗ A` and `Fᵢ ⊗ B` are short exact by Tag 03EX
and the flatness of `F₀`, and the three vertical maps are `Fᵢ ⊗ ι`.  Part (1) reads off the
middle vertical map from the outer two; part (2) reads off the left one from the naturality
square of `F₂ ⊗ · ⟶ F₁ ⊗ ·` at `ι`, which exhibits `(F₂ ⊗ ι) ≫ (F₁ ⊗ ι)`-at-`B` as the
composite of a monomorphism by Tag 03EX with a monomorphism by the flatness of `F₁`.

Both arguments are carried out in the tensor order `F ⊗ ·`, which is the order in which Tag
03EX's short exactness is stated in the *other* variable, and transported to the order `· ⊗ F`
that the definition of flatness uses by a single braiding at the very end
(`DCAG.SheafOfModules.FlatTwoOutOfThree.Presheaf.flipIso`,
`DCAG.SheafOfModules.Tensor.sheafTensorBraiding`).  This keeps the symmetry of the tensor
product to a single use.

**Universes.** The sheaf statements leave the object universe `u`, the morphism universe `v`
and the universe `w` of the sections of the structure sheaf independent; the module universe is
`w`, which is forced by Tag 03EX and not chosen here (see
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/FlatCoverTensorExactness.lean`: the
flat cover of
a sheaf of modules is a free module on its sections, so it is an object of `SheafOfModules.{z}`
only when `w ≤ z`).  The 03EX input is
`DCAG.SheafOfModules.FlatCover.sheafTensorRight_shortExact_of_isFlat_X₃`, whose flat covers
are sheafified free presheaves of modules rather than direct sums of extensions by zero, and
which is therefore free of the small-site pin of
`DCAG.SheafOfModules.FlatTensorShortExact.sheafTensorRight_shortExact_of_flat`.

The presheaf statements still pin a small site with all four universes equal.  They are deduced
from the sheaf case for the trivial topology, and that route needs weak sheafification and local
bijectivity for `⊥`, which Mathlib's instances supply only for a small site; the pin is
therefore in the *deduction*, not in Tag 03EX.

## References

* [The Stacks Project, Tag 03EY](https://stacks.math.columbia.edu/tag/03EY)
* [The Stacks Project, Tag 03EX](https://stacks.math.columbia.edu/tag/03EX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u w

namespace DCAG.SheafOfModules.FlatTwoOutOfThree

/-! ### Sheaves of modules -/

section Sheaf

-- The sections universe `w` is independent of the two site universes, so Mathlib's
-- size-restricted instances do not supply the sheaf-condition composition through which
-- `DCAG.SheafOfModules.Tensor.ringSheaf` and `IsFlat` are stated.
attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})

/-- If `T(f, A)` is a monomorphism and `T(Y, -)` preserves the monomorphism `ι`, then
`T(X, -)` preserves `ι` too, by the naturality square of `T(f, -)`. -/
private theorem mono_map_obj_of_mono_app {D E : Type*} [Category D] [Category E] [Abelian E]
    (T : D ⥤ D ⥤ E) {X Y A B : D} (f : X ⟶ Y) (ι : A ⟶ B) [Mono ι]
    [PreservesFiniteLimits (T.obj Y)] (hf : Mono ((T.map f).app A)) :
    Mono ((T.obj X).map ι) :=
  DCAG.SheafOfModules.FlatTensorShortExact.mono_of_fac _ ((T.map f).app B)
    ((T.map f).app A ≫ (T.obj Y).map ι) ((T.map f).naturality ι)
    (DCAG.SheafOfModules.FlatTensorShortExact.mono_comp' _ _ hf inferInstance)

/-- Tensoring on the left with a flat sheaf of modules preserves finite limits. -/
private lemma preservesFiniteLimits_sheafTensorObj
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M) :
    PreservesFiniteLimits ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M) :=
  ((exactFunctor_iff _).1 (DCAG.SheafOfModules.exact_sheafTensorObj_of_isFlat R hM)).1

/-- Flatness of a sheaf of modules `M` from the one thing right exactness of `M ⊗ ·` leaves
open: that it preserves monomorphisms. -/
lemma isFlat_of_mono_sheafTensor_map
    (M : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R))
    (hmono : ∀ {A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)}
      (ι : A ⟶ B), Mono ι →
        Mono (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).map ι)) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) M := by
  let T := (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M
  -- Right exactness of `M ⊗ ·` is Tag 05NB.
  let : PreservesFiniteColimits T := by
    have := DCAG.SheafOfModules.preservesColimits_sheafTensorObj R M
    exact PreservesColimitsOfSize.preservesFiniteColimits _
  let : T.PreservesZeroMorphisms := inferInstance
  let : T.PreservesMonomorphisms := { preserves := fun f ↦ hmono f inferInstance }
  let : PreservesColimitsOfShape WalkingParallelPair T :=
    PreservesFiniteColimits.preservesFiniteColimits WalkingParallelPair
  let : ∀ {A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)} (f : A ⟶ B),
      PreservesColimit (parallelPair f 0) T :=
    fun f ↦ PreservesColimitsOfShape.preservesColimit (F := T) (K := parallelPair f 0)
  let : T.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels T
  let : ∀ {A B : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)} (f : A ⟶ B),
      PreservesLimit (parallelPair f 0) T :=
    fun f ↦ Functor.PreservesHomology.preservesKernels (F := T) f
  have hobj : exactFunctor _ _ T :=
    (exactFunctor_iff T).2 ⟨T.preservesFiniteLimits_of_preservesKernels, inferInstance⟩
  exact DCAG.SheafOfModules.isFlat_of_exactFunctor_sheafTensorFlip R M
    ((exactFunctor _ _).prop_of_iso
      ((DCAG.SheafOfModules.Tensor.sheafTensorBraiding R).app M) hobj)

/-- **Tag 03EY, part (2) for sheaves.** In a short exact sequence of sheaves of modules whose
middle and right terms are flat, the left term is flat. -/
@[stacks 03EY "sheaves, part (2)", sga "4 XVII 4.1.1" "(i)"]
theorem isFlat_left_of_shortExact
    (S : ShortComplex (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)))
    (hS : S.ShortExact)
    (h₂ : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) S.X₂)
    (h₃ : AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) S.X₃) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := R) S.X₁ := by
  refine isFlat_of_mono_sheafTensor_map R S.X₁ ?_
  intro A B ι _
  have := preservesFiniteLimits_sheafTensorObj R S.X₂ h₂
  exact mono_map_obj_of_mono_app
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) S.f ι
    (DCAG.SheafOfModules.FlatCover.shortExact_map_sheafTensorFlipObj R S hS h₃ A).mono_f

end Sheaf

/-! ### Presheaves of modules

The presheaf case is deduced from the sheaf case for the trivial topology `⊥`, where
sheafification is an equivalence, so the one genuinely new ingredient is Tag 03EX for
presheaves. -/

namespace Presheaf

open MonoidalCategory AlgebraicGeometry.SheafOfModules

section

variable {C : Type u} [SmallCategory.{u} C] {O : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The objectwise tensor functor `· ⊗ G` of presheaves of modules is additive: it is
isomorphic to the monoidal structure's version, which is. -/
instance additive_tensorRight (G : _root_.PresheafOfModules.{u} (ringPresheaf O)) :
    (PresheafOfModules.tensorRight.{u, u, u, u, u} G).Additive :=
  Functor.additive_of_iso (DCAG.SheafOfModules.FlatCoproduct.tensorRightIso.{u, u, u} O G).symm

end

end Presheaf

end DCAG.SheafOfModules.FlatTwoOutOfThree

end

end
