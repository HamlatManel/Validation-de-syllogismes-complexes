open Formule_Syllogisme
open Proposition.Formule

module Predicate_set = Set.Make (String)
(** Module des ensembles de prédicats représentés par des chaines de caractères
*)

(** Type des remplissages possibles d'un diagramme de Venn *)
type fill = Vide | NonVide

module Diag = Map.Make (Predicate_set)
(** Module des Maps dont les clés sont des ensembles de chaines de caractères *)

type diagramme = fill Diag.t
(** Type des diagrammes de Venn *)

(* --- Fonctions utilitaires pour le formatage --- *)

(** Convertit une valeur de remplissage en chaîne de caractères. *)
let string_of_fill (f : fill) : string = match f with
  | Vide -> "Vide"
  | NonVide -> "Non Vide"

(** Convertit un ensemble de prédicats (Predicate_set.t) en chaîne de caractères
    (ex: "{a, b}" ou "∅"). *)
let string_of_predicate_set (s : Predicate_set.t) : string =
  if Predicate_set.is_empty s then "∅"
     else  let elements = Predicate_set.elements s in
           "{" ^ (String.concat ", " elements) ^ "}"


(** string_of_diag d : conversion d'un diagramme d en une chaine de caractères
*)
let string_of_diag (d : diagramme) : string =
   let bindings = Diag.bindings d in
      let bindings_rev = List.rev bindings in
         let lines = List.map (fun (key, fill_value) ->
            let key_str = string_of_predicate_set key in
               let fill_str = string_of_fill fill_value in
                  key_str ^ " -> " ^ fill_str) bindings_rev in
                  String.concat "\n" lines;;
(* TESTS *)

(** Définition des zones/clés: *)
let zone_empty = Predicate_set.empty;;
let zone_a = Predicate_set.singleton "a";; 
let zone_b = Predicate_set.singleton "b";;
let zone_ac = Predicate_set.(add "c" (singleton "a"));; 

(** Construction du diagramme d1: *)
let d1 = 
  Diag.empty 
  |> Diag.add zone_empty Vide
  |> Diag.add zone_a Vide
  |> Diag.add zone_b Vide
  |> Diag.add zone_ac NonVide
;;



(** Convertit une liste d'atomes (string list) en clé de Map (Predicate_set.t) *)
let predicate_set_of_list (l : string list) : Predicate_set.t =
  List.fold_left (fun acc p -> Predicate_set.add p acc) Predicate_set.empty l;;

(** diag_from_formule alpha f : construit le diagramme de Venn associé à la
    formule f sur les prédicats issus de f ou de alpha *)
let diag_from_formule (alpha : string list) (fs : formule_syllogisme) :
      diagramme list =
   let quantificateur, f_prop = match fs with
    | PourTout f' -> (`PourTout, f')
    | IlExiste f' -> (`IlExiste, f') in
   let table = table_verite_with alpha f_prop in
    match quantificateur with
    | `PourTout -> let d_final = 
       List.fold_left (fun acc (atomes_vrais, est_vrai) ->
       if not est_vrai then 
       let zone_key = predicate_set_of_list atomes_vrais in
          Diag.add zone_key Vide acc 
       else
          acc) Diag.empty table in
          [d_final] 
    | `IlExiste -> let zones_vrais = List.filter (fun (_, est_vrai) -> est_vrai) table in
                      let sorted_zones = 
                      List.sort (fun (l1, _) (l2, _) -> 
                         let len_cmp = compare (List.length l1) (List.length l2) in
                         if len_cmp <> 0 then len_cmp else compare l2 l1) zones_vrais in
                         List.map (fun (atomes_vrais, _) ->
                            let zone_key = predicate_set_of_list atomes_vrais in
                            Diag.singleton zone_key NonVide) sorted_zones;;
 

(** conj_diag d1 d2 : Calcule la combinaison/conjonction de deux diagrammes,
    renvoyant None si incompatibilité *)
let conj_diag (d1 : diagramme) (d2 : diagramme) : diagramme option =
   let incompatible = ref false in
      let merge_fun _ fill1_opt fill2_opt =
       match fill1_opt, fill2_opt with
       | Some Vide, Some NonVide | Some NonVide, Some Vide ->  incompatible := true; None
       | Some f1, Some _ -> Some f1
       | Some f1, None -> Some f1
       | None, Some f2 -> Some f2
       | None, None -> None in
         let d_combined = Diag.merge merge_fun d1 d2 in
            if !incompatible then None 
            else Some d_combined;;

          
(** est_compatible_diag_diag dp dc : teste si le diagramme dp d'une prémisse est
    compatible avec le diagramme dc d'une conclusion *)
let est_compatible_diag_diag (dp : diagramme) (dc : diagramme) : bool =
   Diag.for_all (fun zone_key fill_conclusion ->
       let fill_premisse_opt = Diag.find_opt zone_key dp in
        match fill_premisse_opt with
        | Some fill_premisse -> fill_premisse = fill_conclusion
        | None -> false) dc;;

(** est_compatible_diag_list dp dcs : teste si un diagramme dp d'une prémisse
    est compatible avec un des diagrammes de la liste dcs, diagrammes issus
    d'une conclusion *)
let est_compatible_diag_list (dp : diagramme) (dcs : diagramme list) : bool =
    List.exists (fun dc -> est_compatible_diag_diag dp dc) dcs;;

(** est_compatible_list_list dps dcs : teste si chacun des diagrammes de dps,
    diagrammes issus de prémisses, est compatible avec au moins un des
    diagrammes de dcs, diagrammes issus d'une conclusion *)
let est_compatible_list_list (dps : diagramme list) (dcs : diagramme list) : bool =
  List.for_all (fun dp -> est_compatible_diag_list dp dcs) dps;;

(** conj_list_diag : calcule la conjonction de DEUX listes de diagrammes,
   renvoyant une nouvelle liste de diagrammes (produit cartésien des conjonctions réussies). *)
let conj_list_diag (dps1 : diagramme list) (dps2 : diagramme list) : diagramme list =
   List.concat (List.map (fun dp1 -> List.map (fun dp2 ->
     conj_diag dp1 dp2) dps2) dps1)
   |> List.filter_map (fun opt -> opt);;

(** est_compatible_premisses_conc ps c : teste si une liste de prémisses ps est
    compatible avec une conclusion c *)
let est_compatible_premisses_conc (ps : formule_syllogisme list)
      (c : formule_syllogisme) : bool =
    let all_atomes = 
       let all_prop_formules = List.map (function PourTout f | IlExiste f -> f) (c :: ps) in
          let all_atom_lists = List.map Proposition.Formule.atomes all_prop_formules in
          List.fold_left Proposition.Formule.union_atomes [] all_atom_lists in
             let dcs = diag_from_formule all_atomes c in
                let liste_dps = List.map (diag_from_formule all_atomes) ps in
                   let dps_initial = [Diag.empty] in 
                      let dps_final = 
                      List.fold_left (fun acc_dps next_dps ->
                      conj_list_diag acc_dps next_dps) dps_initial liste_dps in
                      est_compatible_list_list dps_final dcs;;
 

(** temoin_incompatibilite_premisses_conc_opt ps c : renvoie un diagramme de la
    combinaison des prémisses ps incompatible avec la conclusion c s'il existe,
    None sinon *)
let temoin_incompatibilite_premisses_conc_opt (ps : formule_syllogisme list)
    (c : formule_syllogisme) : diagramme option =
    let all_atomes = 
       let all_prop_formules = List.map (function PourTout f | IlExiste f -> f) (c :: ps) in
          let all_atom_lists = List.map Proposition.Formule.atomes all_prop_formules in
          List.fold_left Proposition.Formule.union_atomes [] all_atom_lists in
             let dcs = diag_from_formule all_atomes c in
                let liste_dps = List.map (diag_from_formule all_atomes) ps in
                   let dps_initial = [Diag.empty] in
                      let dps_final = 
                      List.fold_left (fun acc_dps next_dps ->
                      conj_list_diag acc_dps next_dps) dps_initial liste_dps in
                      List.find_opt (fun dp -> not (est_compatible_diag_list dp dcs)) dps_final;;

(** temoins_incompatibilite_premisses_conc ps c : renvoie les diagrammes de la
    combinaison des prémisses ps incompatibles avec la conclusion c *)
let temoins_incompatibilite_premisses_conc (ps : formule_syllogisme list)
      (c : formule_syllogisme) : diagramme list =
      let all_atomes = 
         let all_prop_formules = List.map (function PourTout f | IlExiste f -> f) (c :: ps) in
            let all_atom_lists = List.map Proposition.Formule.atomes all_prop_formules in
            List.fold_left Proposition.Formule.union_atomes [] all_atom_lists in
               let dcs = diag_from_formule all_atomes c in
                  let liste_dps = List.map (diag_from_formule all_atomes) ps in
                     let dps_initial = [Diag.empty] in
                        let dps_final = 
                        List.fold_left (fun acc_dps next_dps ->
                        conj_list_diag acc_dps next_dps) dps_initial liste_dps in
                        List.filter (fun dp -> not (est_compatible_diag_list dp dcs)) dps_final;;

(* ***** Ajouts pour le projet ***** *)

(** negate_diag d renvoie la négation du diagramme d*)
let negate_diag (d : diagramme) : diagramme list =
   let bindings = Diag.bindings d in
      List.map (fun (zone_key, fill_value) ->
      let negated_fill = match fill_value with
        | Vide -> NonVide
        | NonVide -> Vide in
      Diag.singleton zone_key negated_fill) bindings;;

(** negate_diag_list ds renvoie la négation de la liste de diagrammes ds *)
let negate_diag_list (ds : diagramme list) : diagramme list =
  match ds with
  |[] -> [Diag.empty] 
  |_ -> let listes_negations = List.map negate_diag ds in
  match listes_negations with
  |[] -> [Diag.empty]
  |l1 :: l_rest -> List.fold_left conj_list_diag l1 l_rest;;

(** conj_diag_list ds1 ds2 renvoie la conjonction de deux listes de diagrammes
    ds1 et ds2 *)
let conj_diag_list (ds1 : diagramme list) (ds2 : diagramme list) : diagramme list =
   List.concat (List.map (fun d1 -> List.map (fun d2 -> conj_diag d1 d2) ds2) ds1)
   |> List.filter_map (fun opt -> opt);;

(** disj_of_diag_list ds1 ds2 renvoie la disjonction de deux listes de
    diagrammes ds1 et ds2 *)
let disj_of_diag_list (ds1 : diagramme list) (ds2 : diagramme list) : diagramme list =
  ds1 @ ds2;;

(** diags_of_bool_comb alpha b renvoie la liste des diagrammes associés à la
    combinaison booléenne b de formules pour syllogismes, sur les prédicats
    issus de b ou de alpha *)
let rec diags_of_bool_comb (alpha : string list) (b : boolCombSyllogismes) : diagramme list =
   match b with
   |Vrai -> [Diag.empty] 
   |Faux -> [] 
   |Base fs -> diag_from_formule alpha fs
   |Non bc -> let ds = diags_of_bool_comb alpha bc in
    negate_diag_list ds
   |Et (bc1, bc2) -> let ds1 = diags_of_bool_comb alpha bc1 in
                        let ds2 = diags_of_bool_comb alpha bc2 in
                            conj_diag_list ds1 ds2
   |Ou (bc1, bc2) -> let ds1 = diags_of_bool_comb alpha bc1 in
                        let ds2 = diags_of_bool_comb alpha bc2 in
                           disj_of_diag_list ds1 ds2;;
