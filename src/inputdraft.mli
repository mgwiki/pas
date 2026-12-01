(* Copyright (c) 2022 The Proofgold Lava developers *)
(* Copyright (c) 2019 The Dalilcoin developers *)
(* Distributed under the MIT software license, see the accompanying
   file COPYING or http://www.opensource.org/licenses/mit-license.php. *)

open Hash
open Logic
open Mathdata

val input_token : in_channel -> string

val input_theoryspec : in_channel -> theoryspec * hashval option * addr option
    * (string,hashval) Hashtbl.t
    * (hashval,string) Hashtbl.t
    * (hashval,payaddr) Hashtbl.t
    * (bool * hashval,payaddr * (int64 option)) Hashtbl.t

type proposition_source = {
  name : string;
  root : hashval;
  statement : trm;
  offset : int;
  proof_range : (int * int) option;
}

val input_doc_2 : ?on_proposition:((hashval,string) Hashtbl.t -> proposition_source -> unit) ->
    in_channel -> hashval option -> doc * hashval option * addr option
    * (string,stp * hashval) Hashtbl.t
    * (hashval,string) Hashtbl.t
    * (string,hashval) Hashtbl.t
    * (hashval,string) Hashtbl.t
    * (string,hashval) Hashtbl.t
    * (hashval,payaddr) Hashtbl.t * (bool * hashval,payaddr * (int64 option)) Hashtbl.t
    * (hashval,payaddr) Hashtbl.t * (bool * hashval,payaddr * (int64 option)) Hashtbl.t
    * (hashval,int64 * (payaddr * int64) option) Hashtbl.t
