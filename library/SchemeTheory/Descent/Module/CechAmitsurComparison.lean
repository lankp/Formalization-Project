/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/CechAmitsurComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monad.Limits
public import SchemeTheory.Descent.Module.Amitsur

/-!
# Sections of the powers of an object

Let `Y` be an object of a category with finite products and `H` a presheaf. The sections
`H(Y^{p+1})` form a cosimplicial object, which is compared with the Čech conerve of `H(⊤) ⟶ H(Y)`.

## Main definitions

* `DCAG.CechSite.powerSections`: the cosimplicial object `⦋p⦌ ↦ H(Y^{p+1})`.
* `DCAG.CechSite.conerveSectionsComparison`: the morphism from the Čech conerve of `H(⊤) ⟶ H(Y)` to
  it.
* `DCAG.CechSite.conerveSectionsIso`: the isomorphism of cosimplicial objects if this is an
  isomorphism in each degree.
* `DCAG.CechSite.isColimitPowerSectionsCoconeOfAdjunction`: if `H` is left adjoint to a fully
  faithful functor `G` and `Y = G a`, then `H(Y^{p+1})` is the wide pushout of
  `p + 1` copies of `H(Y)` under `H(⊤)`.
* `DCAG.Descent.amitsurCoefficients`: the functor `S ↦ S ⊗[R] M`.

## References

* [Stacks Project, Tag 023F](https://stacks.math.columbia.edu/tag/023F)
* [Stacks Project, Tag 023M](https://stacks.math.columbia.edu/tag/023M)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite

universe w v v' u u' uR uA uM

namespace DCAG.CechSite

/-! ### The sections of the powers of an object -/

section Conerve

variable {D : Type u} [Category.{v} D] [HasFiniteProducts D] (Y : D)
  {A : Type u'} [Category.{v'} A] (H : Dᵒᵖ ⥤ A)

/-- The morphism `H(⊤) ⟶ H(Y)`. -/
noncomputable abbrev sectionsTerminalArrow : Arrow A :=
  Arrow.mk (H.map (terminal.from Y).op)

/-- The cosimplicial object `⦋p⦌ ↦ H(Y^{p+1})`. -/
noncomputable abbrev powerSections : CosimplicialObject A :=
  (cechNerveTerminalFrom Y).rightOp ⋙ H

/-- The morphism `H(⊤) ⟶ H(Y^{p+1})`. -/
noncomputable def powerSectionsHead (n : SimplexCategory) :
    (sectionsTerminalArrow Y H).left ⟶ (powerSections Y H).obj n :=
  H.map (terminal.from ((cechNerveTerminalFrom Y).obj (op n))).op

/-- The morphism `H(Y) ⟶ H(Y^{p+1})` of the `a`-th projection. -/
noncomputable def powerSectionsIncl (n : SimplexCategory) (a : Fin (n.len + 1)) :
    (sectionsTerminalArrow Y H).right ⟶ (powerSections Y H).obj n :=
  H.map (Pi.π (fun _ : Fin (n.len + 1) ↦ Y) a).op

/-- If `f ≫ g = k`, then `K(g) ≫ K(f) = K(k)`. -/
private lemma map_op_comp_eq {E : Type*} [Category E] {B : Type*} [Category B] (K : Eᵒᵖ ⥤ B)
    {X Y Z : E} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (hk : f ≫ g = k) :
    K.map g.op ≫ K.map f.op = K.map k.op := by
  rw [← K.map_comp, ← op_comp, hk]

/-- The composite `H(⊤) ⟶ H(Y) ⟶ H(Y^{p+1})` does not depend on the projection. -/
lemma arrow_comp_powerSectionsIncl (n : SimplexCategory) (a : Fin (n.len + 1)) :
    (sectionsTerminalArrow Y H).hom ≫ powerSectionsIncl Y H n a = powerSectionsHead Y H n :=
  map_op_comp_eq H _ _ _ (terminal.comp_from _)

/-- The cosimplicial structure map of `g` maps the `a`-th projection to the `g a`-th. -/
lemma powerSectionsIncl_comp_map {n m : SimplexCategory} (g : n ⟶ m) (a : Fin (n.len + 1)) :
    powerSectionsIncl Y H n a ≫ (powerSections Y H).map g =
      powerSectionsIncl Y H m (g.toOrderHom a) := by
  exact map_op_comp_eq H _ _ _ (Pi.lift_comp_π _ _)

/-- The cosimplicial structure maps are compatible with the morphisms from `H(⊤)`. -/
lemma powerSectionsHead_comp_map {n m : SimplexCategory} (g : n ⟶ m) :
    powerSectionsHead Y H n ≫ (powerSections Y H).map g = powerSectionsHead Y H m :=
  map_op_comp_eq H _ _ _ (terminal.comp_from _)

/-- The cocone of the `p + 1` morphisms `H(Y) ⟶ H(Y^{p+1})` under `H(⊤)`. -/
noncomputable def powerSectionsCocone (n : SimplexCategory) :
    Cocone (WidePushoutShape.wideSpan (sectionsTerminalArrow Y H).left
      (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).right)
      (fun _ ↦ (sectionsTerminalArrow Y H).hom)) :=
  WidePushoutShape.mkCocone (powerSectionsHead Y H n) (powerSectionsIncl Y H n)
    (arrow_comp_powerSectionsIncl Y H n)

variable [∀ n : ℕ, HasWidePushout (sectionsTerminalArrow Y H).left
  (fun _ : Fin (n + 1) ↦ (sectionsTerminalArrow Y H).right)
  (fun _ ↦ (sectionsTerminalArrow Y H).hom)]

/-- The morphism from the wide pushout of `p + 1` copies of `H(Y)` under `H(⊤)` to `H(Y^{p+1})`. -/
noncomputable def conerveSectionsMap (n : SimplexCategory) :
    (sectionsTerminalArrow Y H).cechConerve.obj n ⟶ (powerSections Y H).obj n :=
  WidePushout.desc (powerSectionsHead Y H n) (powerSectionsIncl Y H n)
    (arrow_comp_powerSectionsIncl Y H n)

/-- The comparison morphism is an isomorphism if `H(Y^{p+1})` is the wide pushout. -/
lemma isIso_conerveSectionsMap (n : SimplexCategory)
    (hc : IsColimit (powerSectionsCocone Y H n)) :
    IsIso (conerveSectionsMap Y H n) := by
  have hmap : conerveSectionsMap Y H n =
      (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc).hom := rfl
  exact hmap ▸ (IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) hc).isIso_hom

/-- The comparison morphism on the `a`-th copy of `H(Y)` is the `a`-th projection. -/
lemma ι_comp_conerveSectionsMap (n : SimplexCategory) (a : Fin (n.len + 1)) :
    WidePushout.ι (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) a ≫
        conerveSectionsMap Y H n = powerSectionsIncl Y H n a :=
  WidePushout.ι_desc (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) _ _ _ a

/-- The comparison morphism is compatible with the morphisms from `H(⊤)`. -/
lemma head_comp_conerveSectionsMap (n : SimplexCategory) :
    WidePushout.head (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) ≫
        conerveSectionsMap Y H n = powerSectionsHead Y H n :=
  WidePushout.head_desc (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) _ _ _

/-- The structure map of `g` on the Čech conerve maps the `a`-th coprojection to the `g a`-th. -/
lemma ι_comp_cechConerve_map {n m : SimplexCategory} (g : n ⟶ m) (a : Fin (n.len + 1)) :
    WidePushout.ι (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) a ≫
        (sectionsTerminalArrow Y H).cechConerve.map g =
      WidePushout.ι (fun _ : Fin (m.len + 1) ↦ (sectionsTerminalArrow Y H).hom)
        (g.toOrderHom a) := by
  rw [Arrow.cechConerve_map]
  exact WidePushout.ι_desc (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) _ _ _ a

/-- The structure maps of the Čech conerve are compatible with the morphisms from `H(⊤)`. -/
lemma head_comp_cechConerve_map {n m : SimplexCategory} (g : n ⟶ m) :
    WidePushout.head (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) ≫
        (sectionsTerminalArrow Y H).cechConerve.map g =
      WidePushout.head (fun _ : Fin (m.len + 1) ↦ (sectionsTerminalArrow Y H).hom) := by
  rw [Arrow.cechConerve_map]
  exact WidePushout.head_desc (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow Y H).hom) _ _ _

/-- The comparison morphisms commute with the cosimplicial structure maps. -/
lemma conerveSectionsMap_naturality {n m : SimplexCategory} (g : n ⟶ m) :
    (sectionsTerminalArrow Y H).cechConerve.map g ≫ conerveSectionsMap Y H m =
      conerveSectionsMap Y H n ≫ (powerSections Y H).map g := by
  refine WidePushout.hom_ext _ _ _ (fun a ↦ ?_) ?_
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (ι_comp_cechConerve_map Y H g a)).trans <|
        (ι_comp_conerveSectionsMap Y H m _).trans <|
          (powerSectionsIncl_comp_map Y H g a).symm.trans <|
            (congrArg (· ≫ _) (ι_comp_conerveSectionsMap Y H n a).symm).trans
              (Category.assoc _ _ _)
  · exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) (head_comp_cechConerve_map Y H g)).trans <|
        (head_comp_conerveSectionsMap Y H m).trans <|
          (powerSectionsHead_comp_map Y H g).symm.trans <|
            (congrArg (· ≫ _) (head_comp_conerveSectionsMap Y H n).symm).trans
              (Category.assoc _ _ _)

/-- The morphism of cosimplicial objects from the Čech conerve of `H(⊤) ⟶ H(Y)` to the sections of
the powers of `Y`. -/
noncomputable def conerveSectionsComparison :
    (sectionsTerminalArrow Y H).cechConerve ⟶ powerSections Y H where
  app n := conerveSectionsMap Y H n
  naturality _ _ g := conerveSectionsMap_naturality Y H g

/-- If every comparison morphism is an isomorphism, then the two cosimplicial objects are
isomorphic. -/
noncomputable def conerveSectionsIso
    (hiso : ∀ n : SimplexCategory, IsIso (conerveSectionsMap Y H n)) :
    (sectionsTerminalArrow Y H).cechConerve ≅ powerSections Y H :=
  haveI : ∀ n, IsIso ((conerveSectionsComparison Y H).app n) := hiso
  haveI : IsIso (conerveSectionsComparison Y H) := NatIso.isIso_of_isIso_app _
  asIso (conerveSectionsComparison Y H)

end Conerve

/-! ### Presheaves given by an adjunction -/

section Adjunction

variable {D : Type u} [Category.{v} D] [HasFiniteProducts D]
  {A : Type u'} [Category.{v'} A] {L : D ⥤ Aᵒᵖ} {G : Aᵒᵖ ⥤ D}

/-- If `G` is fully faithful, then the unit of `L ⊣ G` is an isomorphism at the
powers of `G a`. -/
lemma isIso_unit_app_pi (adj : L ⊣ G) [G.Full] [G.Faithful]
    (a : A) (m : ℕ) :
    IsIso (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a))) :=
  have : Reflective G := { L := L, adj := adj }
  have : HasLimitsOfShape (Discrete (Fin m)) Aᵒᵖ := hasLimitsOfShape_of_reflective G
  Adjunction.isIso_unit_app_of_iso adj (PreservesProduct.iso G fun _ : Fin m ↦ op a).symm

/-- Morphisms to `L` of a power of `G a` are determined by the composites with the projections. -/
lemma hom_ext_map_pi (adj : L ⊣ G) [G.Full] [G.Faithful]
    {a : A} {m : ℕ} {V : Aᵒᵖ} {ψ χ : V ⟶ L.obj (∏ᶜ fun _ : Fin m ↦ G.obj (op a))}
    (hπ : ∀ i : Fin m, ψ ≫ L.map (Pi.π (fun _ : Fin m ↦ G.obj (op a)) i) =
      χ ≫ L.map (Pi.π (fun _ : Fin m ↦ G.obj (op a)) i)) :
    ψ = χ := by
  have := isIso_unit_app_pi adj a m
  have hcancel : ∀ (θ : V ⟶ L.obj (∏ᶜ fun _ : Fin m ↦ G.obj (op a)))
      (q : (∏ᶜ fun _ : Fin m ↦ G.obj (op a)) ⟶ G.obj (op a)),
      ((G.map θ ≫ inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)))) ≫ q) ≫
        adj.unit.app (G.obj (op a)) = G.map (θ ≫ L.map q) := by
    intro θ q
    calc ((G.map θ ≫ inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)))) ≫ q) ≫
          adj.unit.app (G.obj (op a))
        = (G.map θ ≫ inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)))) ≫
            q ≫ adj.unit.app (G.obj (op a)) := Category.assoc _ _ _
      _ = (G.map θ ≫ inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)))) ≫
            adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)) ≫ G.map (L.map q) :=
          congrArg _ (adj.unit_naturality q).symm
      _ = G.map θ ≫ inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a))) ≫
            adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a)) ≫ G.map (L.map q) :=
          Category.assoc _ _ _
      _ = G.map θ ≫ G.map (L.map q) := congrArg _ (IsIso.inv_hom_id_assoc _ _)
      _ = G.map (θ ≫ L.map q) := (G.map_comp _ _).symm
  exact G.map_injective
    ((cancel_mono (inv (adj.unit.app (∏ᶜ fun _ : Fin m ↦ G.obj (op a))))).1
      (Pi.hom_ext (f := fun _ : Fin m ↦ G.obj (op a)) _ _ fun i ↦
        (cancel_mono (adj.unit.app (G.obj (op a)))).1
          ((hcancel ψ _).trans
            ((congrArg (fun t ↦ G.map t) (hπ i)).trans (hcancel χ _).symm))))

/-- Morphisms from the sections of a power of `G a` are determined by the composites with the
morphisms of the projections. -/
lemma hom_ext_powerSectionsIncl (adj : L ⊣ G) [G.Full] [G.Faithful]
    (a : A) (n : SimplexCategory) {W : A}
    {φ χ : (powerSections (G.obj (op a)) L.leftOp).obj n ⟶ W}
    (hπ : ∀ i : Fin (n.len + 1), powerSectionsIncl (G.obj (op a)) L.leftOp n i ≫ φ =
      powerSectionsIncl (G.obj (op a)) L.leftOp n i ≫ χ) :
    φ = χ :=
  Quiver.Hom.op_inj (hom_ext_map_pi adj (a := a) (m := n.len + 1) (ψ := φ.op) (χ := χ.op)
    fun i ↦ congrArg Quiver.Hom.op (hπ i))

/-- The sections of the terminal object are the initial object. -/
noncomputable def sectionsTerminalLeftIsoOfAdjunction (adj : L ⊣ G) [G.Full] [G.Faithful]
    [PreservesLimitsOfSize.{0, 0} G] {X : A} (hX : IsInitial X) :
    L.leftOp.obj (op (⊤_ D)) ≅ X :=
  (L.mapIso (terminalIsTerminal.uniqueUpToIso
      (IsTerminal.isTerminalObj G _ (terminalOpOfInitial hX))) ≪≫
    asIso (adj.counit.app (op X))).unop.symm

/-- The morphism `H(⊤) ⟶ H(G a)` is the morphism from the initial object to `a`. -/
noncomputable def sectionsTerminalArrowIsoOfAdjunction (adj : L ⊣ G) [G.Full] [G.Faithful]
    [PreservesLimitsOfSize.{0, 0} G] {X : A} (hX : IsInitial X) {a : A} (f : X ⟶ a) :
    sectionsTerminalArrow (G.obj (op a)) L.leftOp ≅ Arrow.mk f :=
  Arrow.isoMk (sectionsTerminalLeftIsoOfAdjunction adj hX)
    (asIso (adj.counit.app (op a))).unop.symm
    ((hX.ofIso (sectionsTerminalLeftIsoOfAdjunction adj hX).symm).hom_ext _ _)

section Desc

variable (adj : L ⊣ G) [G.Full] [G.Faithful] (a : A) (n : SimplexCategory)
  (s : Cocone (WidePushoutShape.wideSpan (sectionsTerminalArrow (G.obj (op a)) L.leftOp).left
    (fun _ : Fin (n.len + 1) ↦ (sectionsTerminalArrow (G.obj (op a)) L.leftOp).right)
    (fun _ ↦ (sectionsTerminalArrow (G.obj (op a)) L.leftOp).hom)))

/-- The morphism from the sections of a power of `G a` given by a cocone. -/
noncomputable def powerSectionsDesc :
    (powerSections (G.obj (op a)) L.leftOp).obj n ⟶ s.pt :=
  (inv (adj.counit.app (op s.pt)) ≫ L.map (Pi.lift
    (f := fun _ : Fin (n.len + 1) ↦ G.obj (op a))
    fun i ↦ G.map ((s.ι.app (some i)).op ≫ adj.counit.app (op a)))).unop

/-- The morphism `powerSectionsDesc` on the `i`-th projection is the `i`-th leg of the cocone. -/
lemma powerSectionsIncl_comp_powerSectionsDesc (i : Fin (n.len + 1)) :
    powerSectionsIncl (G.obj (op a)) L.leftOp n i ≫ powerSectionsDesc adj a n s =
      s.ι.app (some i) := by
  have hc : L.map (G.map ((s.ι.app (some i)).op ≫ adj.counit.app (op a))) =
      adj.counit.app (op s.pt) ≫ (s.ι.app (some i)).op :=
    (cancel_mono (adj.counit.app (op a))).1
      ((adj.counit_naturality ((s.ι.app (some i)).op ≫ adj.counit.app (op a))).trans
        (Category.assoc _ _ _).symm)
  have hop : (inv (adj.counit.app (op s.pt)) ≫ L.map (Pi.lift
          (f := fun _ : Fin (n.len + 1) ↦ G.obj (op a))
          fun j ↦ G.map ((s.ι.app (some j)).op ≫ adj.counit.app (op a)))) ≫
        L.map (Pi.π (fun _ : Fin (n.len + 1) ↦ G.obj (op a)) i) =
      (s.ι.app (some i)).op := by
    rw [Category.assoc, ← L.map_comp, Pi.lift_comp_π, hc, IsIso.inv_hom_id_assoc]
  exact Quiver.Hom.op_inj hop

end Desc

/-- The sections of a power of `G a` are the wide pushout of the sections of `G a` under those of
the terminal object. -/
noncomputable def isColimitPowerSectionsCoconeOfAdjunction (adj : L ⊣ G) [G.Full] [G.Faithful]
    (a : A) (n : SimplexCategory) :
    IsColimit (powerSectionsCocone (G.obj (op a)) L.leftOp n) where
  desc s := powerSectionsDesc adj a n s
  fac s j := by
    obtain _ | i := j
    · obtain ⟨i⟩ : Nonempty (Fin (n.len + 1)) := ⟨0⟩
      change powerSectionsHead (G.obj (op a)) L.leftOp n ≫ _ = _
      rw [← arrow_comp_powerSectionsIncl (G.obj (op a)) L.leftOp n i, Category.assoc,
        powerSectionsIncl_comp_powerSectionsDesc]
      exact s.w (WidePushoutShape.Hom.init i)
    · exact powerSectionsIncl_comp_powerSectionsDesc adj a n s i
  uniq s φ hφ :=
    hom_ext_powerSectionsIncl adj a n fun i ↦
      (hφ (some i)).trans (powerSectionsIncl_comp_powerSectionsDesc adj a n s i).symm

end Adjunction

end DCAG.CechSite

/-! ### The coefficients of the Amitsur complex -/

namespace DCAG.Descent

open DCAG.CechSite

/-- The functor `S ↦ S ⊗[R] M` from commutative algebras over the lifted ring `R` to `R`-modules. -/
noncomputable abbrev amitsurCoefficients (R : Type uR) (M : Type uM) [CommRing R]
    [AddCommGroup M] [Module R M] :
    CommAlgCat.{max uR uA} (ULift.{uA} R) ⥤ ModuleCat.{max uR uA uM} R :=
  tensorModuleFunctor (ULift.{uA} R) M ⋙
    ModuleCat.restrictScalars (algebraMap R (ULift.{uA} R))

end DCAG.Descent
