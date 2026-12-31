/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/CechAmitsurComparisonOnTheSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Preliminaries.CohomologyOnSites.Cech.ComplexOnTheSlice
public import SchemeTheory.Descent.Module.CechAmitsurComparison
public import SchemeTheory.Descent.Module.CechComplexAndAmitsur

/-!
# The Čech complex of a covering by one object and the Amitsur complex

Let `V ⟶ T` be a morphism and `H` a presheaf of `R`-modules on the objects over `T`.

## Main definitions

* `DCAG.CechSite.sliceSingletonCechCosimplicialIso`: the Čech cosimplicial object of `{V ⟶ T}` is
  the one of the sections of the powers of `V` over `T`.
* `DCAG.Descent.sliceCechCosimplicialObjectIsoAmitsurOfPowerSections`: it is `(A/R)_• ⊗[R] M` if the
  sections of the powers of `V` are the powers of `A` tensored with `M`.

## Main results

* `DCAG.Descent.isZero_sliceCechCohomology_singleton_succ_of_powerSections`: in this case the higher
  Čech cohomology vanishes if `A` is faithfully flat over `R`.
* `DCAG.Descent.isZero_sliceCechCohomology_singleton_succ_of_adjunction_of_powerSections`: the same
  for rings of sections given by an adjunction.

## References

* [Stacks Project, Tag 023F](https://stacks.math.columbia.edu/tag/023F)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe w v v' u u' uR uA uM

namespace DCAG.CechSite

section Singleton

variable {C : Type u} [Category.{v} C] {T V : C} (h : V ⟶ T) [HasFiniteProducts (Over T)]
  {A : Type u'} [Category.{v'} A] [HasProducts.{w} A] [Preadditive A]
  (H : (Over T)ᵒᵖ ⥤ A)

/-- The projection from the Čech cosimplicial object of `{V ⟶ T}` in degree `n` to its only
factor. -/
noncomputable def sliceSingletonCechProj (n : SimplexCategory) :
    (sliceCechCosimplicialObject (PreZeroHypercover.singleton.{w} h) H).obj n ⟶
      (powerSections (Over.mk h) H).obj n :=
  Pi.π (fun _ : (Fin (n.len + 1) → PUnit.{w + 1}) ↦
    (powerSections (Over.mk h) H).obj n) (fun _ ↦ PUnit.unit)

/-- The inverse of `sliceSingletonCechProj`. -/
noncomputable def sliceSingletonCechSect (n : SimplexCategory) :
    (powerSections (Over.mk h) H).obj n ⟶
      (sliceCechCosimplicialObject (PreZeroHypercover.singleton.{w} h) H).obj n :=
  Pi.lift (fun _ : (Fin (n.len + 1) → PUnit.{w + 1}) ↦ 𝟙 _)

/-- The composite of `sliceSingletonCechSect` and `sliceSingletonCechProj` is the identity. -/
lemma sliceSingletonCechSect_comp_proj (n : SimplexCategory) :
    sliceSingletonCechSect h H n ≫ sliceSingletonCechProj.{w} h H n = 𝟙 _ := Pi.lift_comp_π _ _

/-- The composite of `sliceSingletonCechProj` and `sliceSingletonCechSect` is the identity. -/
lemma sliceSingletonCechProj_comp_sect (n : SimplexCategory) :
    sliceSingletonCechProj.{w} h H n ≫ sliceSingletonCechSect h H n = 𝟙 _ := by
  refine Pi.hom_ext _ _ (fun i ↦ ?_)
  obtain rfl : (fun _ : Fin (n.len + 1) ↦ PUnit.unit) = i := Subsingleton.elim _ _
  calc (sliceSingletonCechProj.{w} h H n ≫ sliceSingletonCechSect h H n) ≫
        sliceSingletonCechProj.{w} h H n
      = sliceSingletonCechProj.{w} h H n ≫
          (sliceSingletonCechSect h H n ≫ sliceSingletonCechProj.{w} h H n) :=
        Category.assoc _ _ _
    _ = sliceSingletonCechProj.{w} h H n ≫ 𝟙 _ := by rw [sliceSingletonCechSect_comp_proj]
    _ = sliceSingletonCechProj.{w} h H n := Category.comp_id _
    _ = 𝟙 _ ≫ sliceSingletonCechProj.{w} h H n := (Category.id_comp _).symm

/-- The projections commute with the cosimplicial structure maps. -/
lemma sliceSingletonCechProj_naturality {n m : SimplexCategory} (g : n ⟶ m) :
    (sliceCechCosimplicialObject (PreZeroHypercover.singleton.{w} h) H).map g ≫
        sliceSingletonCechProj.{w} h H m =
      sliceSingletonCechProj.{w} h H n ≫
        (powerSections (Over.mk h) H).map g := by
  change (Pi.lift (fun i : Fin (m.len + 1) → PUnit.{w + 1} ↦
      Pi.π (fun _ : (Fin (n.len + 1) → PUnit.{w + 1}) ↦
          (powerSections (Over.mk h) H).obj n)
        (fun a ↦ i (g.toOrderHom a)) ≫
        (powerSections (Over.mk h) H).map g)) ≫
      Pi.π (fun _ : (Fin (m.len + 1) → PUnit.{w + 1}) ↦
        (powerSections (Over.mk h) H).obj m) (fun _ ↦ PUnit.unit) = _
  exact Pi.lift_comp_π _ _

/-- The projections as a morphism of cosimplicial objects. -/
noncomputable def sliceSingletonCechProjNatTrans :
    sliceCechCosimplicialObject (PreZeroHypercover.singleton.{w} h) H ⟶
      powerSections (Over.mk h) H where
  app n := sliceSingletonCechProj.{w} h H n
  naturality _ _ g := sliceSingletonCechProj_naturality.{w} h H g

/-- The projection `sliceSingletonCechProj` is an isomorphism. -/
lemma isIso_sliceSingletonCechProj (n : SimplexCategory) :
    IsIso (sliceSingletonCechProj.{w} h H n) :=
  ⟨sliceSingletonCechSect h H n, sliceSingletonCechProj_comp_sect.{w} h H n,
    sliceSingletonCechSect_comp_proj.{w} h H n⟩

/-- The Čech cosimplicial object of `{V ⟶ T}` is the cosimplicial object of the sections of the
powers of `V` over `T`. -/
noncomputable def sliceSingletonCechCosimplicialIso :
    sliceCechCosimplicialObject (PreZeroHypercover.singleton.{w} h) H ≅
      powerSections (Over.mk h) H :=
  haveI : ∀ n, IsIso ((sliceSingletonCechProjNatTrans.{w} h H).app n) :=
    fun n ↦ isIso_sliceSingletonCechProj.{w} h H n
  haveI : IsIso (sliceSingletonCechProjNatTrans.{w} h H) := NatIso.isIso_of_isIso_app _
  asIso (sliceSingletonCechProjNatTrans.{w} h H)

end Singleton

end DCAG.CechSite

namespace DCAG.Descent

open DCAG.CechSite

variable {R : Type uR} {A : Type uA} {M : Type uM} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]
  {C : Type u} [Category.{v} C] [HasFiniteLimits C] {T V : C} (h : V ⟶ T)
  (H : (Over T)ᵒᵖ ⥤ ModuleCat.{max uR uA uM} R)
  (Γ : (Over T)ᵒᵖ ⥤ CommAlgCat.{max uR uA} (ULift.{uA} R))

/-- The Čech cosimplicial object of `{V ⟶ T}` with coefficients in `H` is `(A/R)_• ⊗[R] M` if the
sections of `H` on the powers of `V` are those of `Γ` tensored with `M`, the ring map `Γ(⊤) ⟶ Γ(V)`
is `R → A`, and the sections of `Γ` on the powers of `V` are the tensor powers. -/
noncomputable def sliceCechCosimplicialObjectIsoAmitsurOfPowerSections
    (hpow : powerSections (Over.mk h) H ≅
      powerSections (Over.mk h) Γ ⋙ amitsurCoefficients.{uR, uA, uM} R M)
    (harrow : sectionsTerminalArrow (Over.mk h) Γ ≅ algebraMapArrow R A)
    (hiso : ∀ n : SimplexCategory, IsIso (conerveSectionsMap (Over.mk h) Γ n)) :
    sliceCechCosimplicialObject (PreZeroHypercover.singleton.{max uR uA uM} h) H ≅
      (amitsurAugmentation R A M).right :=
  sliceSingletonCechCosimplicialIso.{max uR uA uM} h H ≪≫ hpow ≪≫
    Functor.isoWhiskerRight (conerveSectionsIso (Over.mk h) Γ hiso).symm
        (amitsurCoefficients.{uR, uA, uM} R M) ≪≫
      Functor.isoWhiskerRight (CosimplicialObject.cechConerve.mapIso harrow)
        (amitsurCoefficients.{uR, uA, uM} R M)

/-- Under the hypotheses of `sliceCechCosimplicialObjectIsoAmitsurOfPowerSections`, the higher Čech
cohomology of `{V ⟶ T}` vanishes if `A` is faithfully flat over `R`. -/
theorem isZero_sliceCechCohomology_singleton_succ_of_powerSections [Module.FaithfullyFlat R A]
    (hpow : powerSections (Over.mk h) H ≅
      powerSections (Over.mk h) Γ ⋙ amitsurCoefficients.{uR, uA, uM} R M)
    (harrow : sectionsTerminalArrow (Over.mk h) Γ ≅ algebraMapArrow R A)
    (hiso : ∀ n : SimplexCategory, IsIso (conerveSectionsMap (Over.mk h) Γ n)) (p : ℕ) :
    IsZero (sliceCechCohomology (PreZeroHypercover.singleton.{max uR uA uM} h) H (p + 1)) :=
  (exactAt_amitsurCochainComplex_succ R A M p).isZero_homology.of_iso
    ((HomologicalComplex.homologyFunctor (ModuleCat.{max uR uA uM} R)
      (ComplexShape.up ℕ) (p + 1)).mapIso
      (sliceCechComplexIsoOfCosimplicialIso (PreZeroHypercover.singleton.{max uR uA uM} h)
        (sliceCechCosimplicialObjectIsoAmitsurOfPowerSections h H Γ hpow harrow hiso)))

section Adjunction

variable {L : Over T ⥤ (CommAlgCat.{max uR uA} (ULift.{uA} R))ᵒᵖ}
  {G : (CommAlgCat.{max uR uA} (ULift.{uA} R))ᵒᵖ ⥤ Over T}

/-- If `L ⊣ G` with `G` fully faithful, then the sections on the powers of
`G a` are the tensor powers. -/
theorem isIso_conerveSectionsMap_of_adjunction (adj : L ⊣ G) [G.Full] [G.Faithful]
    (a : CommAlgCat.{max uR uA} (ULift.{uA} R))
    (n : SimplexCategory) :
    IsIso (conerveSectionsMap (G.obj (op a)) L.leftOp n) :=
  isIso_conerveSectionsMap _ _ n (isColimitPowerSectionsCoconeOfAdjunction adj a n)

/-- Let `L ⊣ G` with `G` fully faithful. The higher Čech cohomology of
`{G a ⟶ T}` vanishes if `A` is faithfully flat over `R`, the ring map `L(⊤) ⟶ L(G a)` is `R → A`,
and the sections of `H` on the powers of `G a` are those of `L` tensored with `M`. -/
theorem isZero_sliceCechCohomology_singleton_succ_of_adjunction_of_powerSections
    [Module.FaithfullyFlat R A] (adj : L ⊣ G) [G.Full] [G.Faithful]
    (a : CommAlgCat.{max uR uA} (ULift.{uA} R))
    (hpow : powerSections (G.obj (op a)) H ≅
      powerSections (G.obj (op a)) L.leftOp ⋙ amitsurCoefficients.{uR, uA, uM} R M)
    (harrow : sectionsTerminalArrow (G.obj (op a)) L.leftOp ≅ algebraMapArrow R A)
    (p : ℕ) :
    IsZero (sliceCechCohomology
      (PreZeroHypercover.singleton.{max uR uA uM} (G.obj (op a)).hom) H (p + 1)) :=
  isZero_sliceCechCohomology_singleton_succ_of_powerSections (G.obj (op a)).hom H L.leftOp
    hpow harrow (fun n ↦ isIso_conerveSectionsMap_of_adjunction adj a n) p

end Adjunction

end DCAG.Descent
