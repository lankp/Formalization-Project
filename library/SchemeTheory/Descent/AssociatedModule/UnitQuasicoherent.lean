/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/UnitQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.FullyFaithful
public import SchemeTheory.Descent.PullbackSectionsSheaf.Basic
public import SchemeTheory.Descent.SectionsPullbackComparison.Comparison
public import SchemeTheory.TopologiesOnSchemes.FpqcQuasicoherentSheaf

/-!
# The unit of the associated-module adjunction at a quasi-coherent module

Stacks 0GN7 says that `𝓕 ↦ 𝓕^a` is fully faithful on quasi-coherent modules, and
`SchemeTheory.Descent.AssociatedModule.FullyFaithful` reduces it to the single
statement `AlgebraicGeometry.BigFppfOver.UnitIsoOnQuasicoherent`: the unit
`𝓕 ⟶ (𝓕^a)|_{S_Zar}` of `AlgebraicGeometry.BigFppfOver.associatedModuleAdjunction` is an
isomorphism at every quasi-coherent `𝓕`.  This file proves that statement **from the sheaf
condition for the pullback-sections presheaf**, and hence from Stacks 03DT.

The unit argument itself is given for **each of the five topologies**
`τ ∈ {Zariski, étale, smooth, syntomic, fppf}`, as
`AlgebraicGeometry.BigFppfOver.isIso_baseUnit_app_of_isSheaf`, and the fppf statement
`AlgebraicGeometry.BigFppfOver.isIso_unit_app_of_isSheaf` is its `τ = fppf` instance; the file
is described below in the fppf case, which is the one the rest of this chain consumes.  What the
`τ`-form needs beyond the fppf one is nothing: Stacks 070S (1) is available at every `τ` as
`AlgebraicGeometry.BigFppfOver.baseAssociatedModuleIsoSections`, and the comparison morphisms are
one morphism serving all five sites.  The `τ`-form's sheaf hypothesis is discharged in
`StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseFullyFaithful`, which is where
Stacks 0GN7 for the big site is proved and tagged.

The route is the one the source takes.  Stacks 070S (1),
`AlgebraicGeometry.BigFppfOver.associatedModuleIsoSections`, presents `𝓕^a` as the fppf
sheafification of the presheaf `(f : T → S) ↦ Γ(T, f^*𝓕)` of Stacks 03DS.  Over an open `U` of
`S` the unit is then the composite of two maps: the map which pulls a section of `𝓕` over `U`
back to the open subscheme `U`, which is
`AlgebraicGeometry.BigFppfOver.sectionsUnit`; and the sheafification map of the
pullback-sections presheaf, evaluated at `U` viewed in the big fppf site.  The first is an
isomorphism because pullback along an open immersion is restriction, and the second is an
isomorphism exactly when the pullback-sections presheaf is already a sheaf — which is Stacks
03DT.

Taking sections of a sheafification is therefore **not** what makes the unit an isomorphism:
Stacks 070S (1) alone does not suffice, because the sections of a sheafification at an object
are not the sections of the presheaf there.  What is needed beyond 070S (1) is the sheaf
condition itself, and in this library that is
`AlgebraicGeometry.quasiCoherentPresheaf_isSheaf_fpqc`, which carries the hypothesis
`AlgebraicGeometry.FpqcDescentOfQuasicoherentHoms` — the full-faithfulness half of Stacks 023T.
See the implementation notes.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.toOver`: the big fppf category over `S`, mapped to the schemes
  over `S`; it remembers the structure morphism, which is what the pullback-sections presheaf
  needs.

## Main results

* `CategoryTheory.isIso_left_of_comp_eq` and
  `CategoryTheory.isIso_left_of_comp_eq_comp`: cancelling an isomorphism on the right of a
  composite which is known to be an isomorphism, stated with the objects as variables so that
  the two spellings of a middle object never have to be identified.
* `CategoryTheory.Adjunction.unit_comp_map_unit_comp`: for two adjunctions `LP ⊣ RP` and
  `LS ⊣ RS` and a morphism `c` out of `LP.obj X`, the transpose of the `LS`-unit at `LP.obj X`
  becomes, after composing with `RP RS LS c`, the transpose of `c` composed with the `LS`-unit
  at the target of `c`.
* `CategoryTheory.Adjunction.isIso_unit_app_of_isIso_unit_app`: two left adjoints of one
  functor have their units isomorphisms at the same objects.
* `AlgebraicGeometry.isIso_pullbackSectionHom_ι`: **pulling a section of a module back to an
  open subscheme is bijective**, for an arbitrary module on an arbitrary scheme.

## Implementation notes

Nothing here is tagged, and the reason is that every statement below still carries a hypothesis:
what this file does is replace the bespoke
`AlgebraicGeometry.BigFppfOver.UnitIsoOnQuasicoherent` by
`AlgebraicGeometry.FpqcDescentOfQuasicoherentHoms`, which is the hypothesis of Stacks 03DT and
is shared with `SchemeTheory.Descent.PullbackSectionsSheaf.Basic`.  That
hypothesis is no longer open — it is the theorem
`AlgebraicGeometry.fpqcDescentOfQuasicoherentHoms` of
`SchemeTheory.Descent.FpqcHomSheafRefinement`, which this file does not import
— so the hypothesis-free forms, and the `stacks` attributes, live downstream in
`StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FullyFaithfulUnconditional` (the fppf
case) and `StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.BaseFullyFaithful` (every `τ`,
where **Stacks 0GN7 for the big site is tagged**).

The identification of the unit is `CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app`
applied to the two adjunctions whose left adjoints are
`CategoryTheory.SheafOfModules.pullback` and its description
`CategoryTheory.SheafOfModules.PullbackConstruction.adjunction` as a sheafified presheaf-level
pullback: the forgetful functor carries the unit of the second to the transpose of the
sheafification map, and that is an equality of presheaf morphisms which holds by `rfl`.

Three transparency obstacles are avoided by stating the step with the objects as variables rather
than by rewriting in place.  The middle object of a
composite has two spellings — sections of a pushforward over an open, and sections over the
preimage of that open — and `CategoryTheory.IsIso` carries the objects explicitly, so an
instance for a factor is not found at the composite's spelling even when the two are
definitionally equal; `CategoryTheory.isIso_left_of_comp_eq_comp` takes the factors as
hypotheses instead.  For the same reason bijectivity of
`AlgebraicGeometry.pullbackSectionHom` is assembled as a statement about *functions*, through
`CategoryTheory.ConcreteCategory.isIso_iff_bijective`, rather than as a composite of
isomorphisms.  And `CategoryTheory.NatIso.isIso_app_of_isIso` is not found for an isomorphism
of functors out of `AlgebraicGeometry.Scheme.Modules`, whose `CategoryTheory.Category` instance
is definitionally but not syntactically the `CategoryTheory.SheafOfModules` one, so the
cancellation is done inside `CategoryTheory.Adjunction.isIso_unit_app_of_isIso_unit_app`, where
the categories are variables.

## References

* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
* [Stacks Project, Tag 070S](https://stacks.math.columbia.edu/tag/070S)
* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03DT](https://stacks.math.columbia.edu/tag/03DT)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe v₁ v₂ v₃ w₁ w₂ w₃ u

namespace CategoryTheory

/-- **Cancelling an isomorphism on the right.**  If `f ≫ g` is known to equal an isomorphism
`h` and `g` is an isomorphism, then `f` is an isomorphism.  The three morphisms are explicit
arguments and the isomorphism hypotheses are explicit too, so that the statement applies
whichever of the definitionally equal spellings of the middle object the composite was
elaborated at. -/
public theorem isIso_left_of_comp_eq {C : Type w₁} [Category.{v₁} C] {X Y Z : C} {f : X ⟶ Y}
    {g : Y ⟶ Z} {h : X ⟶ Z} (hfg : f ≫ g = h) (hg : IsIso g) (hh : IsIso h) : IsIso f := by
  have := hg
  have : IsIso (f ≫ g) := hfg ▸ hh
  exact IsIso.of_isIso_comp_right f g

/-- **Cancelling an isomorphism on the right of a composite of isomorphisms.**  This is
`CategoryTheory.isIso_left_of_comp_eq` with the right-hand side presented as a composite, which
is how the comparisons of this file arise. -/
public theorem isIso_left_of_comp_eq_comp {C : Type w₁} [Category.{v₁} C] {W X Y Z : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ W} {v : W ⟶ Z} (hfg : f ≫ g = u ≫ v) (hg : IsIso g)
    (hu : IsIso u) (hv : IsIso v) : IsIso f := by
  have := hu
  have := hv
  exact isIso_left_of_comp_eq hfg hg inferInstance

namespace Adjunction

variable {C : Type w₁} [Category.{v₁} C] {D : Type w₂} [Category.{v₂} D]
  {E : Type w₃} [Category.{v₃} E] {LP : C ⥤ D} {RP : D ⥤ C} {LS : D ⥤ E} {RS : E ⥤ D}

/-- **Transposing a unit through a second adjunction.**  Let `LP ⊣ RP` and `LS ⊣ RS` be
adjunctions and let `c : LP.obj X ⟶ Q`.  The transpose of the `LS`-unit at `LP.obj X`, composed
with the image under `RP RS LS` of `c`, is the transpose `su` of `c` composed with the
`LS`-unit at `Q`.

Applied to the presheaf-level pullback--pushforward adjunction and to the sheafification of
presheaves of modules, this says that the unit of the associated-module adjunction becomes, up
to isomorphisms, the map which pulls sections back followed by sheafification. -/
public theorem unit_comp_map_unit_comp (adjP : LP ⊣ RP) (adjS : LS ⊣ RS) (X : C) {Q : D}
    (c : LP.obj X ⟶ Q) {su : X ⟶ RP.obj Q} (hc : adjP.unit.app X ≫ RP.map c = su) :
    (adjP.unit.app X ≫ RP.map (adjS.unit.app (LP.obj X))) ≫ RP.map (RS.map (LS.map c)) =
      su ≫ RP.map (adjS.unit.app Q) := by
  rw [Category.assoc, ← RP.map_comp, adjS.unit_naturality c, RP.map_comp, ← Category.assoc, hc]

/-- **Two left adjoints of one functor have their units isomorphisms at the same objects.**  The
comparison of the two left adjoints is `CategoryTheory.Adjunction.leftAdjointUniq`, and
`CategoryTheory.Adjunction.unit_leftAdjointUniq_hom_app` identifies the one unit with the other
composed with its image. -/
public theorem isIso_unit_app_of_isIso_unit_app {L L' : C ⥤ D} {R : D ⥤ C} (adj1 : L ⊣ R)
    (adj2 : L' ⊣ R) (X : C) (h : IsIso (adj2.unit.app X)) : IsIso (adj1.unit.app X) :=
  isIso_left_of_comp_eq (unit_leftAdjointUniq_hom_app adj1 adj2 X) inferInstance h

end Adjunction

end CategoryTheory

namespace AlgebraicGeometry

/-- A restriction map of a module on a scheme between two opens which are equal is an
isomorphism: a morphism of the poset of opens between equal objects is `eqToHom`. -/
public theorem Scheme.Modules.isIso_presheaf_map_of_eq {X : Scheme.{u}} (M : X.Modules)
    {V W : X.Opens} (h : V ≤ W) (hVW : W = V) : IsIso (M.presheaf.map (homOfLE h).op) := by
  rw [Subsingleton.elim (homOfLE h) (eqToHom hVW.symm), eqToHom_op]
  infer_instance

/-- **The unit of the pullback--pushforward adjunction of an open immersion is an isomorphism on
sections over its own open.**  Pullback along the inclusion of an open `U` is restriction to `U`
(`AlgebraicGeometry.Scheme.Modules.restrictFunctorIsoPullback`), and the unit of the restriction
adjunction is, over `U`, the restriction map to `U.ι ''ᵁ (U.ι ⁻¹ᵁ U) = U`. -/
public theorem Scheme.Modules.isIso_unit_app_app_ι {S : Scheme.{u}} (F : S.Modules)
    (U : S.Opens) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction U.ι)
    (Scheme.Modules.pullbackPushforwardAdjunction U.ι) F, Scheme.Modules.Hom.comp_app]
  have h2 : IsIso (((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app U) := by
    rw [Scheme.Modules.restrictAdjunction_unit_app_app]
    exact F.isIso_presheaf_map_of_eq _ (by simp)
  exact IsIso.comp_isIso

/-- **Pulling a section of a module back to an open subscheme is bijective.**  For an open `U`
of `S` and any `𝒪_S`-module `F`, the map `Γ(F, U) ⟶ Γ(U.ι^*F, ⊤)` of
`AlgebraicGeometry.pullbackSectionHom` is an isomorphism: it is the unit of the
pullback--pushforward adjunction of `U.ι` over `U`, which is an isomorphism by
`AlgebraicGeometry.Scheme.Modules.isIso_unit_app_app_ι`, followed by the restriction map along
`U.ι ⁻¹ᵁ U = ⊤`.

Bijectivity of the underlying functions is composed rather than the isomorphisms themselves,
because the middle object of the composite has two definitionally equal spellings; see the
implementation notes. -/
public theorem isIso_pullbackSectionHom_ι {S : Scheme.{u}} (F : S.Modules) (U : S.Opens) :
    IsIso (pullbackSectionHom U.ι F U ⊤ (Scheme.Opens.top_le_ι_preimage le_rfl)) := by
  have h1 := Scheme.Modules.isIso_unit_app_app_ι F U
  have h4 := Scheme.Modules.isIso_presheaf_map_of_eq ((Scheme.Modules.pullback U.ι).obj F)
    (Scheme.Opens.top_le_ι_preimage (V := U) (U := U) le_rfl) (by simp)
  have b1 := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U)
  have b2 := ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.pullback U.ι).obj F).presheaf.map
        (homOfLE (Scheme.Opens.top_le_ι_preimage (V := U) (U := U) le_rfl)).op)
  exact (ConcreteCategory.isIso_iff_bijective _).2 (b2.comp b1)

namespace BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The big fppf category over `S`, mapped to the schemes over `S`.  Unlike
`AlgebraicGeometry.BigFppfOver.toScheme` it remembers the structure morphism, which is what the
pullback-sections presheaf of Stacks 03DS needs. -/
public abbrev toOver : BigFppfOver B S hS ⥤ Over S :=
  Over.post (X := B.obj hS) B.inclusion

/-- The canonical functor from the big fppf category over `S` to the schemes over `S`
preserves fibre products: it does so after forgetting the structure morphism, and
`CategoryTheory.Over.forget` reflects fibre products. -/
public instance preservesPullbacks_toOver :
    PreservesLimitsOfShape WalkingCospan (toOver B S hS) := by
  have : PreservesLimitsOfShape WalkingCospan (toOver B S hS ⋙ Over.forget S) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan (toScheme B S hS))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Over.forget S)

end BigFppfOver

end AlgebraicGeometry

end
