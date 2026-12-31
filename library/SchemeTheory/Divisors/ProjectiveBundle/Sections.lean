/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Blowup.TerminalRelativeProj
public import SchemeTheory.Divisors.InvertibleQuotient.Basic
public import SchemeTheory.Divisors.ProjectiveBundle.Section
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic

/-!
# Sections of a projective bundle and invertible quotients

Let `F` be a quasi-coherent module on a scheme `X` and `π : 𝐏(F) ⟶ X` its projective bundle. An
invertible module on `𝐏(F)` with an epimorphism from `π^*F` onto it assigns to a section `σ` of `π`
the invertible quotient `F ≅ σ^*π^*F ⟶ σ^*𝒪(1)`. If it is universal, this is a bijection from the
sections of `π` to the isomorphism classes of invertible quotients of `F`.

## Main definitions

* `DCAG.RelativeProj.TautologicalDatum`: an invertible module on `𝐏(F)` with an epimorphism from
  `π^*F`.
* `DCAG.RelativeProj.TautologicalDatum.pullbackQuotient`: the invertible quotient given by a
  section.
* `DCAG.RelativeProj.TautologicalDatum.Classifies`: a section classifies a given quotient.
* `DCAG.RelativeProj.TautologicalDatum.sectionsMap`: the map from sections to classes of quotients.
* `DCAG.RelativeProj.TautologicalDatum.IsUniversal`: every quotient is classified by exactly one
  section.
* `DCAG.RelativeProj.TautologicalDatum.sectionsEquivInvertibleQuotients`: the bijection.

## Implementation notes

`DCAG.RelativeProj.tautologicalDatum` is a tautological datum for every quasi-coherent module.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.RelativeProj

open DCAG.Divisors

/-- An invertible module on `𝐏(F)` with an epimorphism onto it from the pullback of `F`, such as
`𝒪(1)` with the universal quotient map. -/
structure TautologicalDatum (X : Scheme.{u}) (F : X.Modules) [F.IsQuasicoherent] where
  /-- The tautological invertible module, `𝒪_{𝐏(F)}(1)`. -/
  twist : (projectiveBundle X F).Modules
  /-- The module is invertible. -/
  invertible : DCAG.SheafOfModules.IsInvertible (projectiveBundle X F).presheaf
    (projectiveBundle X F).ringCatSheaf.2 twist
  /-- The tautological quotient map `π^*F ⟶ 𝒪(1)`. -/
  univ : (Scheme.Modules.pullback (projectiveBundleToBase X F)).obj F ⟶ twist
  /-- The quotient map is an epimorphism. -/
  epi_univ : Epi univ

namespace TautologicalDatum

variable {X : Scheme.{u}} {F : X.Modules} [F.IsQuasicoherent]

/-- The pullback `F ≅ σ^*π^*F ⟶ σ^*𝒪(1)` of the tautological quotient map along a section `σ`. -/
def pullbackQuotientMap (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) :
    F ⟶ (Scheme.Modules.pullback σ).obj D.twist :=
  (Scheme.Modules.pullbackId X).inv.app F ≫
    (Scheme.Modules.pullbackCongr hσ).inv.app F ≫
    (Scheme.Modules.pullbackComp σ (projectiveBundleToBase X F)).inv.app F ≫
    (Scheme.Modules.pullback σ).map D.univ

/-- The pullback of the tautological quotient map along a section is an epimorphism. -/
instance epi_pullbackQuotientMap (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) : Epi (D.pullbackQuotientMap σ hσ) := by
  have := D.epi_univ
  unfold pullbackQuotientMap
  infer_instance

/-- The invertible quotient of `F` given by a section of `π`. -/
def pullbackQuotient (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) : InvertibleQuotient X F where
  L := (Scheme.Modules.pullback σ).obj D.twist
  invertible :=
    @DCAG.Modules.isInvertible_pullback _ _ σ D.twist D.invertible
  q := D.pullbackQuotientMap σ hσ
  epi := inferInstance

/-- The quotient map of `D.pullbackQuotient σ hσ` is `D.pullbackQuotientMap σ hσ`. -/
@[simp]
theorem pullbackQuotient_q (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) :
    (D.pullbackQuotient σ hσ).q = D.pullbackQuotientMap σ hσ :=
  rfl

/-- The section `σ` classifies `Q` if `Q` is isomorphic, as a quotient of `F`, to the quotient given
by `σ`. -/
def Classifies (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) (Q : InvertibleQuotient X F) : Prop :=
  (D.pullbackQuotient σ hσ).IsEquivalent Q

/-- The section `σ` classifies `Q` if and only if there is an isomorphism `σ^*𝒪(1) ≅ Q.L` compatible
with the quotient maps. -/
theorem classifies_iff (D : TautologicalDatum X F) (σ : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) (Q : InvertibleQuotient X F) :
    D.Classifies σ hσ Q ↔
      ∃ α : (Scheme.Modules.pullback σ).obj D.twist ≅ Q.L,
        D.pullbackQuotientMap σ hσ ≫ α.hom = Q.q :=
  Iff.rfl

/-- A section classifies the quotient that it gives. -/
theorem classifies_pullbackQuotient (D : TautologicalDatum X F)
    (σ : X ⟶ projectiveBundle X F) (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X) :
    D.Classifies σ hσ (D.pullbackQuotient σ hσ) :=
  (invertibleQuotientSetoid X F).refl _

/-- The map from the sections of `π` to the isomorphism classes of invertible quotients of `F`. -/
def sectionsMap (D : TautologicalDatum X F) :
    { σ : X ⟶ projectiveBundle X F // σ ≫ projectiveBundleToBase X F = 𝟙 X } →
      InvertibleQuotientClass X F :=
  fun σ ↦ Quotient.mk (invertibleQuotientSetoid X F) (D.pullbackQuotient σ.1 σ.2)

/-- The map `sectionsMap` sends `σ` to the class of `Q` if and only if `σ` classifies `Q`. -/
theorem sectionsMap_eq_iff (D : TautologicalDatum X F)
    (σ : { σ : X ⟶ projectiveBundle X F // σ ≫ projectiveBundleToBase X F = 𝟙 X })
    (Q : InvertibleQuotient X F) :
    D.sectionsMap σ = Quotient.mk (invertibleQuotientSetoid X F) Q ↔ D.Classifies σ.1 σ.2 Q :=
  Quotient.eq (r := invertibleQuotientSetoid X F)

/-- A tautological datum is universal if every invertible quotient of `F` is classified by exactly
one section of `π`. -/
class IsUniversal (D : TautologicalDatum X F) : Prop where
  /-- Every invertible quotient is classified by a section. -/
  exists_classifies : ∀ Q : InvertibleQuotient X F, ∃ σ : X ⟶ projectiveBundle X F,
    ∃ hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X, D.Classifies σ hσ Q
  /-- A section is determined by the quotient it classifies. -/
  eq_of_classifies : ∀ (σ σ' : X ⟶ projectiveBundle X F)
    (hσ : σ ≫ projectiveBundleToBase X F = 𝟙 X)
    (hσ' : σ' ≫ projectiveBundleToBase X F = 𝟙 X) (Q : InvertibleQuotient X F),
    D.Classifies σ hσ Q → D.Classifies σ' hσ' Q → σ = σ'

/-- For a universal tautological datum, `sectionsMap` is bijective. -/
theorem bijective_sectionsMap (D : TautologicalDatum X F) [hD : D.IsUniversal] :
    Function.Bijective D.sectionsMap := by
  refine ⟨fun σ σ' h ↦ Subtype.ext ?_, Quotient.ind fun Q ↦ ?_⟩
  · exact hD.eq_of_classifies σ.1 σ'.1 σ.2 σ'.2 (D.pullbackQuotient σ'.1 σ'.2)
      ((D.sectionsMap_eq_iff σ _).1 h) (D.classifies_pullbackQuotient σ'.1 σ'.2)
  · obtain ⟨σ, hσ, h⟩ := hD.exists_classifies Q
    exact ⟨⟨σ, hσ⟩, (D.sectionsMap_eq_iff ⟨σ, hσ⟩ Q).2 h⟩

/-- The bijection between the sections of `π : 𝐏(F) ⟶ X` and the isomorphism classes of invertible
quotients of `F`, for a universal tautological datum. -/
def sectionsEquivInvertibleQuotients (D : TautologicalDatum X F) [D.IsUniversal] :
    { σ : X ⟶ projectiveBundle X F // σ ≫ projectiveBundleToBase X F = 𝟙 X } ≃
      InvertibleQuotientClass X F :=
  Equiv.ofBijective D.sectionsMap D.bijective_sectionsMap

/-- The bijection sends `σ` to the class of the quotient given by `σ`. -/
@[simp]
theorem sectionsEquivInvertibleQuotients_apply (D : TautologicalDatum X F) [D.IsUniversal]
    (σ : { σ : X ⟶ projectiveBundle X F // σ ≫ projectiveBundleToBase X F = 𝟙 X }) :
    D.sectionsEquivInvertibleQuotients σ =
      Quotient.mk (invertibleQuotientSetoid X F) (D.pullbackQuotient σ.1 σ.2) :=
  rfl

/-- The section given by an invertible quotient is a closed immersion. -/
instance isClosedImmersion_symm_apply (D : TautologicalDatum X F) [D.IsUniversal]
    (c : InvertibleQuotientClass X F) :
    IsClosedImmersion (D.sectionsEquivInvertibleQuotients.symm c).1 :=
  isClosedImmersion_of_section_projectiveBundleToBase X F _
    (D.sectionsEquivInvertibleQuotients.symm c).2

end TautologicalDatum

end DCAG.RelativeProj

end
