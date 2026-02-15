open DiagVenn
open Formule_Syllogisme
open Proposition.Formule


(** generer_toutes_zones ats génère toutes les zones possibles (Predicate_set.t) à partir d'une liste
    d'atomes ats en utilisant la combinatoire. *)
let rec generer_toutes_zones (ats : string list) : Predicate_set.t list =
    match ats with
    |[] -> [Predicate_set.empty] 
    |atom :: rest -> let sub_zones = generer_toutes_zones rest in
      List.concat (List.map (fun zone_sans_atom ->
      let zone_avec_atom = Predicate_set.add atom zone_sans_atom in
        [zone_sans_atom; zone_avec_atom]) sub_zones);;

(** complete_diags d ats renvoie la liste des extensions complètes de d en
    considérant les atomes de la liste ats pour considérer les zones à
    compléter. Par exemple, un diagramme défini par une contrainte vide sur une
    zone A pourrait être complété en considérant les zones définies par une
    liste d'atomes [A; B; C]. *)
let complete_diags (d : diagramme) (ats : string list) : diagramme list =
   let all_zones = generer_toutes_zones ats in
      let undefined_zones = List.filter (fun zone ->
         match Diag.find_opt zone d with
          |Some _ -> false 
          |None -> true) all_zones in
         let rec complete_recursive (zones_to_fill : Predicate_set.t list) (acc_diags : diagramme list) : diagramme list =
            match zones_to_fill with
             |[] -> acc_diags
             |zone :: rest ->
            let new_diags = List.concat (List.map (fun d_current ->
               let d_with_vide = Diag.add zone Vide d_current in
                  let d_with_nonvide = Diag.add zone NonVide d_current in
                     [d_with_vide; d_with_nonvide]) acc_diags) in
                      complete_recursive rest new_diags in
                        complete_recursive undefined_zones [d];;

(** is_contradiction d1 d2 teste si les diagrammes d1 et d2 sont en
    contradiction, c'est-à-dire s'il existe une zone non-vide de d1 qui est vide
    dans d2 ou inversement *)
let is_contradiction (d1 : diagramme) (d2 : diagramme) : bool =
   Diag.exists (fun zone constraint_d1 ->
      match Diag.find_opt zone d2 with
       |Some constraint_d2 ->
        (constraint_d1 = NonVide && constraint_d2 = Vide) || (constraint_d1 = Vide && constraint_d2 = NonVide)
       |None -> false) d1;;

(** est_contre_exemple de ds_conclusion teste si un diagramme complet
    de est en contradiction avec tous les diagrammes ds_conclusion. *)
let est_contre_exemple (de : diagramme) (ds_conclusion : diagramme list) : bool =
   List.for_all (fun dc -> is_contradiction de dc) ds_conclusion;;

(** extraire_formule bc construit une formule propositionnelle équivalente
    pour l'extraction des atomes. *)
let rec extraire_formule (bc : boolCombSyllogismes) : formule =
    match bc with
     |Vrai -> Top 
     |Faux -> Bot
     |Base (PourTout f) | Base (IlExiste f) -> f
     |Et (bc1, bc2) -> Et (extraire_formule bc1, extraire_formule bc2)
     |Ou (bc1, bc2) -> Ou (extraire_formule bc1, extraire_formule bc2)
     |Non bc' -> Non (extraire_formule bc');;

(** est_valid_premiss_conc b1 b2 teste si pour deux combinaisons booléennes de
    formules pour syllogismes b1 et b2, b1 valide b2*)
let est_valid_premiss_conc (b1 : boolCombSyllogismes) (b2 : boolCombSyllogismes) : bool =
   let all_atomes =
      let prop_f1 = extraire_formule b1 in
         let prop_f2 = extraire_formule b2 in
        Proposition.Formule.union_atomes (Proposition.Formule.atomes prop_f1) (Proposition.Formule.atomes prop_f2) in
            let ds_premisses = DiagVenn.diags_of_bool_comb all_atomes b1 in
               let ds_conclusion = DiagVenn.diags_of_bool_comb all_atomes b2 in
                  let has_invalidating_extension (dp : diagramme) : bool =
                     let complete_extensions = complete_diags dp all_atomes in
                        List.exists (fun de -> est_contre_exemple de ds_conclusion) complete_extensions in
                          not (List.exists has_invalidating_extension ds_premisses);;
  

(** temoins_invalidite_premisses_conc b1 b2 renvoie les diagrammes de la
    combinaison des prémisses b1 invalidant la conclusion b2 *)
let temoins_invalidite_premisses_conc (b1 : boolCombSyllogismes) (b2 : boolCombSyllogismes) : diagramme list =
   let all_atomes =
      let prop_f1 = extraire_formule b1 in
         let prop_f2 = extraire_formule b2 in
            Proposition.Formule.union_atomes (Proposition.Formule.atomes prop_f1) (Proposition.Formule.atomes prop_f2) in
            let ds_premisses = DiagVenn.diags_of_bool_comb all_atomes b1 in
               let ds_conclusion = DiagVenn.diags_of_bool_comb all_atomes b2 in
                 List.filter (fun dp ->
                  let complete_extensions = complete_diags dp all_atomes in
                    List.exists (fun de -> est_contre_exemple de ds_conclusion) complete_extensions) ds_premisses;;
