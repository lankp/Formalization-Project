/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonDef.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stacks 03FD as a named isomorphism

`ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying` states Stacks 03FD as an existence:
*there is* a comparison between the cohomology of a sheaf of modules and the cohomology of its
underlying abelian sheaf. A choice carries no information beyond the normalization it was chosen
with, and for the comparisons over the objects of the site the existence form quantifies
`∀ U, ∃ eU`, so the comparisons for two different objects are chosen independently and no
relation between them can be recovered. This file replaces the existence statement by a named
isomorphism.

## Main definitions and results

* `ModuleSheafCohomology.comparisonIso`: for an exact functor `F` and a left exact functor `G`
  corepresented by `X`, with `F ⋙ G` corepresented by `Y` and with `Ext`-acyclicity of `F` on
  injectives against `X`, the comparison `(F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n`, in
  *every* degree and as a `def`. It is the degreewise component of an isomorphism of
  `δ`-functors, `comparisonDeltaIso`.
* `ModuleSheafCohomology.globalSectionsComparisonIso`,
  `ModuleSheafCohomology.sectionsComparisonIso`: the two instances of Stacks 03FD, for global
  sections and for sections over an object `U` of the site, with their degree-zero
  normalizations. `exists_moduleSheafCohomologyIsoUnderlying` recovers the existence statement
  from them, so that the two forms cannot drift apart.

## Implementation notes

The construction is the `δ`-functor argument of
`Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison`, reassembled so
that nothing is chosen. The two sides of the comparison are made `δ`-functors by transporting
the `δ`-functor `extDeltaFunctor` on `Ext` along `extFunctorObjIsoRightDerived`, the degreewise
identification of `Ext` out of a corepresenting object with the right-derived functors of the
corepresented functor; both transports are universal, so Stacks 010U produces a unique
isomorphism of `δ`-functors extending any isomorphism in degree zero, and the canonical
degree-zero isomorphism is taken. This differs from the existence version in two ways: the
degrees are not treated by separate constructions, and the comparison in positive degree is no
longer only known to exist.

What this does **not** provide is naturality in the object `U` of the site — but it does provide
naturality in the corepresentation data, which is everything about it that is not specific to the
site. See the last section of this docstring.

## Naturality

Compatibility with restriction says, for `f : U ⟶ V`, that the comparisons for `U` and for `V`
commute with the maps `NatTrans.rightDerived` induces on cohomology from restriction of sections.
Both maps to be compared are morphisms of `δ`-functors out of the universal `δ`-functor of the
`V` side, so Stacks 010S reduces the claim to degree zero, where both comparisons are the
canonical `degreeZeroIso`. That argument is carried out in full generality here, in
`comparisonIso_naturality`: for any `ρ : G' ⟶ G`, `x : X ⟶ X'`, `y : Y ⟶ Y'` whose
corepresentations match up, the comparison commutes with `NatTrans.rightDerived ρ` in every
degree. Its inputs are

* `extFunctorObjIsoRightDerived_naturality` — the identification of `Ext` with right-derived
  functors is natural in the corepresenting object. In positive degree this is
  `rightDerivedCoyonedaSuccIso_naturality`, read on the chosen injective resolution through
  `extLeftHomologyMapDataFst`; in degree zero it is `extZeroIsoCoyoneda_naturality` together
  with `toRightDerivedZero_naturality_functor`, which is naturality of
  `Functor.toRightDerivedZero` in the *functor* (Mathlib has it only in the object);
* `extDeltaFunctorPrecomp` — precomposition on `Ext` is a morphism of `δ`-functors, which is
  `Ext.comp_assoc`;
* `selfDerivedDeltaFunctorRestriction` and `derivedDeltaFunctorRestriction` — the two halves
  that package the above as morphisms of the transported `δ`-functors;
* `degreeZeroIso_naturality` — the degree-zero case.

What is still missing, and all that is missing, is the *site-level* instantiation: for `f : U ⟶ V`
one must produce the three maps and the two compatibilities that `comparisonIso_naturality`
consumes, namely that `evaluationRepresentation` is natural in `U` against restriction of
sections, and that `tensorSheafHomIso` is natural in the abelian presheaf `P`. The second needs
`tensorSheafHomIso` to stop being `no_expose`; the extension-of-scalars adjunction data of
`ModuleCohomologyComparison` it unfolds to is already public, so there is no visibility cascade
left to open. It is bookkeeping about that adjunction, not homological algebra.

In particular the two clauses of Stacks 01F1 this file was built for are not blocked on anything
deeper: not on a missing long exact sequence for `Functor.rightDerived`, and not on any choice.

## References

* [Stacks: Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks: Tag 010U](https://stacks.math.columbia.edu/tag/010U)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits CategoryTheory.Abelian

namespace ModuleSheafCohomology

/-! ### `Functor.toRightDerivedZero` is natural in the functor

Mathlib's `InjectiveResolution.toRightDerivedZero'_naturality` moves the object; these two move
the functor. They are what identifies `NatTrans.rightDerived` in degree zero with the
transformation it was derived from, and so are the degree-zero input to the naturality of the
comparison in the corepresenting object. -/

/-! ### `Ext` out of a corepresenting object computes right-derived functors -/

section Corepresented

universe v u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]

/-- **`Ext` out of a corepresenting object computes right-derived functors.** For an additive,
left exact `G : A ⥤ Ab` corepresented by `X`, the `Ext`-functors out of `X` are the right-derived
functors of `G`, in every degree. In degree zero this is the corepresentation composed with left
exactness of `G`; in positive degree it is `rightDerivedCoyonedaSuccIso`, the identification of
`Ext` in the second variable with the right-derived functors of `preadditiveCoyoneda`,
transported along the corepresentation by `rightDerivedIso`.

This is the constructive content of `nonempty_extFunctorObj_iso_rightDerived`. The two degree
ranges are built by different constructions and no compatibility between them is claimed; what
normalizes the comparisons assembled from this is the degree-zero component of the `δ`-functor
isomorphism, not this definition. -/
def extFunctorObjIsoRightDerived (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G]
    (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) :
    ∀ n : ℕ, extFunctorObj X n ≅ G.rightDerived n
  | 0 => extZeroIsoCoyoneda X ≪≫ α.symm ≪≫ G.rightDerivedZeroIsoSelf.symm
  | n + 1 => (rightDerivedCoyonedaSuccIso X n).symm ≪≫ rightDerivedIso α.symm (n + 1)

/-! ### Naturality in the corepresenting object

The comparison of `Ext` with right-derived functors is natural in the corepresenting object.
This is the input a compatibility with restriction needs, and the two lemmas below are its
positive-degree and degree-zero halves. -/

end Corepresented

/-! ### The comparison as an isomorphism of `δ`-functors -/

section Comparison

universe v u u'

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{v} A] [HasInjectiveResolutions A]
  {B : Type u'} [Category.{v} B] [Abelian B] [HasExt.{v} B] [HasInjectiveResolutions B]
  [EnoughInjectives B]

/-- The `δ`-functor on the right-derived functors of a corepresented functor on `B` itself,
obtained by transporting the `δ`-functor structure of `Ext` along
`extFunctorObjIsoRightDerived`. Its component functors are literally the `H.rightDerived n`. -/
@[ega "0 12.1.1" "more general"]
def selfDerivedDeltaFunctor (H : B ⥤ Ab.{v}) [H.Additive] [PreservesFiniteLimits H] (Y : B)
    (γ : H ≅ preadditiveCoyoneda.obj (op Y)) : DeltaFunctor B Ab.{v} :=
  (extDeltaFunctor (𝟭 B) Y).ofIso (fun n => H.rightDerived n)
    (fun n => extFunctorObjIsoRightDerived H Y γ n)

/-- The transported `δ`-functor is universal: `Ext` out of anything vanishes in positive degree
against an injective object. -/
@[ega "0 12.1.1" "more general"]
lemma selfDerivedDeltaFunctor_isUniversal (H : B ⥤ Ab.{v}) [H.Additive]
    [PreservesFiniteLimits H] (Y : B) (γ : H ≅ preadditiveCoyoneda.obj (op Y)) :
    (selfDerivedDeltaFunctor H Y γ).IsUniversal :=
  have : (extDeltaFunctor (𝟭 B) Y).IsUniversal :=
    extDeltaFunctor_isUniversal (𝟭 B) Y (by
      intro I _ n e
      change Ext.{v} Y I (n + 1) at e
      exact Ext.eq_zero_of_injective e)
  DeltaFunctor.ofIso_isUniversal _ _ _

/-- The `δ`-functor on `F ⋙ G.rightDerived n` for an exact `F` and a corepresented `G`, obtained
by transporting the `δ`-functor structure of `Ext` in the second variable precomposed with `F`
along `extFunctorObjIsoRightDerived`. Its component functors are literally the
`F ⋙ G.rightDerived n`. -/
@[sga "4 V 2.1.1" "more general"]
def derivedDeltaFunctor (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : G ≅ preadditiveCoyoneda.obj (op X)) : DeltaFunctor B Ab.{v} :=
  (extDeltaFunctor F X).ofIso (fun n => F ⋙ G.rightDerived n)
    (fun n => Functor.isoWhiskerLeft F (extFunctorObjIsoRightDerived G X α n))

omit [HasExt.{v} B] [HasInjectiveResolutions B] in
/-- The transported `δ`-functor is universal exactly when the underlying `Ext`-`δ`-functor is,
which is the acyclicity hypothesis: `Ext X (F.obj I) (n + 1)` vanishes for injective `I`. -/
lemma derivedDeltaFunctor_isUniversal (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G] (X : A)
    (α : G ≅ preadditiveCoyoneda.obj (op X))
    (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext.{v} X (F.obj I) (n + 1)), e = 0) :
    (derivedDeltaFunctor F G X α).IsUniversal :=
  have : (extDeltaFunctor F X).IsUniversal := extDeltaFunctor_isUniversal F X h
  DeltaFunctor.ofIso_isUniversal _ _ _

variable (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : A ⥤ Ab.{v}) [G.Additive] [PreservesFiniteLimits G]

/-- **The canonical degree-zero comparison.** Both `(F ⋙ G).rightDerived 0` and
`F ⋙ G.rightDerived 0` are canonically `F ⋙ G`, by left exactness; this is the resulting
isomorphism between them. No hypothesis beyond left exactness is used, and nothing is chosen. -/
def degreeZeroIso : (F ⋙ G).rightDerived 0 ≅ F ⋙ G.rightDerived 0 :=
  (F ⋙ G).rightDerivedZeroIsoSelf ≪≫ Functor.isoWhiskerLeft F G.rightDerivedZeroIsoSelf.symm

variable (X : A) (α : G ≅ preadditiveCoyoneda.obj (op X)) (Y : B)
  (β : preadditiveCoyoneda.obj (op Y) ≅ F ⋙ preadditiveCoyoneda.obj (op X))
  (h : ∀ (I : B) [Injective I] (n : ℕ) (e : Ext.{v} X (F.obj I) (n + 1)), e = 0)

/-- The corepresentation of `F ⋙ G` by `Y` obtained from the corepresentation `α` of `G` by `X`
and the identification `β` of maps out of `Y` with maps out of `X` after `F`. -/
def compCorepresentation : F ⋙ G ≅ preadditiveCoyoneda.obj (op Y) :=
  Functor.isoWhiskerLeft F α ≪≫ β.symm

/-- **The comparison of Stacks 03FD as an isomorphism of `δ`-functors.** Deriving `F ⋙ G` and
deriving `G` after `F` are both universal `δ`-functors — the first because `Ext` is, the second
because of the acyclicity hypothesis `h` — so by Stacks 010U there is a unique isomorphism of
`δ`-functors between them extending the canonical degree-zero isomorphism `degreeZeroIso`.
This is it. -/
def comparisonDeltaIso :
    selfDerivedDeltaFunctor (F ⋙ G) Y (compCorepresentation F G X α Y β) ≅
      derivedDeltaFunctor F G X α :=
  haveI := selfDerivedDeltaFunctor_isUniversal (F ⋙ G) Y (compCorepresentation F G X α Y β)
  haveI := derivedDeltaFunctor_isUniversal F G X α h
  DeltaFunctor.IsUniversal.isoOfIso (degreeZeroIso F G)

/-- **Stacks 03FD, constructively.** For an exact functor `F` and a left exact functor `G`
corepresented by `X`, such that `Ext X (F.obj I) (n + 1)` vanishes on injectives `I`, deriving
the composite `F ⋙ G` agrees with applying `F` and deriving `G`, in every degree. This is a
named isomorphism, not a choice: it is the degreewise component of `comparisonDeltaIso`. -/
def comparisonIso (n : ℕ) : (F ⋙ G).rightDerived n ≅ F ⋙ G.rightDerived n where
  hom := (comparisonDeltaIso F G X α Y β h).hom.app n
  inv := (comparisonDeltaIso F G X α Y β h).inv.app n
  hom_inv_id := congrArg (fun η => η.app n) (comparisonDeltaIso F G X α Y β h).hom_inv_id
  inv_hom_id := congrArg (fun η => η.app n) (comparisonDeltaIso F G X α Y β h).inv_hom_id

end Comparison

/-! ### The two instances of Stacks 03FD -/

section Site

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u})

/-- Global sections of abelian sheaves form an additive functor. -/
local instance : (Sheaf.Γ J Ab.{u}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Taking sections over `U` is an additive functor on abelian sheaves. -/
local instance (U : C) : ((sheafSections J Ab.{u}).obj (op U)).Additive where
  map_add := by intros; rfl

/-- Taking sections over `U` preserves finite limits of abelian sheaves. -/
local instance (U : C) :
    PreservesFiniteLimits ((sheafSections J Ab.{u}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J Ab.{u}).symm

attribute [local instance] toSheaf_preservesFiniteColimits

/-- **Stacks 03FD for sections over an object of the site, as a named isomorphism.** Deriving
sections over `U` of a sheaf of modules and then forgetting agrees, in every degree, with
forgetting to an abelian sheaf and deriving sections over `U` there. Sections over `U` of abelian
sheaves are corepresented by the sheafification of the free abelian presheaf on `yoneda.obj U`
(`evaluationRepresentation`), and the acyclicity hypothesis is
`ext_eq_zero_of_injective_toSheaf`.

Unlike `moduleSheafCohomologyIsoUnderlying`, which quantifies `∀ U, ∃ eU`, this is one named
isomorphism depending on `U`; that is what makes a compatibility with restriction a meaningful
statement at all. -/
def sectionsComparisonIso (U : C) (n : ℕ) :
    (SheafOfModules.toSheaf.{u} R ⋙ (sheafSections J Ab.{u}).obj (op U)).rightDerived n ≅
      SheafOfModules.toSheaf.{u} R ⋙ ((sheafSections J Ab.{u}).obj (op U)).rightDerived n :=
  comparisonIso (SheafOfModules.toSheaf.{u} R) ((sheafSections J Ab.{u}).obj (op U)) _
    (evaluationRepresentation J U)
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj
      (tensorPresheaf R.obj (yoneda.obj U ⋙ AddCommGrpCat.free)))
    (tensorSheafHomIso J R (yoneda.obj U ⋙ AddCommGrpCat.free))
    (fun I _ index extension => ext_eq_zero_of_injective_toSheaf J R I U index extension) n

end Site

end ModuleSheafCohomology

end
