module

public import PeakReview.Proofs.MixZ28.Part0015

/-! Mixed root zero, proposed leaf ranks 26019352 through 26041824. Every instruction is checked by kernel reduction. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M0

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_lrlrrrrllrrrlllrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x7e3e0b9c4e7474ea1ce1b8dc07b19da6b60db98c1b87563acc3cb34769c73860ec769a06ba63a35cc6b9807e5a1ecb417389d4eac3ac76719a0ec759839c7380f96cc6d38da6d037335a6d0db03b336635b1ad1b36366c06d6d1b1b368d9b073369b403d3a4796cc72d98e80ece3364766c6b61ce39c1b30766673630ecd8d9b0e71cc369b47380796cc6b30ece366c3666d1b00ec9d1e67318e874ceb631d074e8eb1d0e9d1d4e801d6c6e31d335c983be0d3b87a6b41b8397631d1d3a3a743973801e9d61d3a8726e38c3d63cb43ab1d96837139d1ce183ce8f0ce661eb1e56873c19ce39c301e6663b48f38dc334769d1ad36860eb31e4771c668f4ce9c20e9d99874eb00
  decide +kernel

theorem part_lrlrrrrllrrrlllrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrlllrlrrl part_lrlrrrrllrrrlllrlrrr

theorem part_lrlrrrrllrrrlllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrlllrlrl part_lrlrrrrllrrrlllrlrr

theorem part_lrlrrrrllrrrlllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrll part_lrlrrrrllrrrlllrlr

theorem part_lrlrrrrllrrrlllrrlllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6aea67538753a3b327506cd686c8ed1da873c1c8d6f28dd43ca76711b53b4c8366ce0dc7072b67531d33a9d06cda1c835764e8dad89e43c9c6da63a0d9cc7538eca740db1c1b6a39b0ec768371c1ad6ce34766c46b699a357336306d6c6c35b4c36b63661ab5b1a06ea3750f29d991d4ecc81b35b0dc0dc7174cdb270e5b4c36731d2ea7036c700
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x6cda370b5cc71b2da6c3686b4e39731c1d6c4e8d5ccd89d90d6d2746ad6c63c81b4da39b039b51cda1b6a39b506cd8dc0da6e1b16cd8cd6cc6cd835b630d9c6ce1a6cd9b0e66c1b4b5b31b40d699b4db06b98738e634da6b60d96d360395b3636391ad9b11b32da668d5b36368d06b2e66b61b30d6b630e66c5b3368d986cb66ce1b00e674c74cea61b35b01b36370ba66b98e1ccd67074cd6b49d0e99ae4e81b3636c0399b19ccd670d9b30da71ae63a1ccdc70369b1b3607368e6c39b47360e71ce07334e4d9b86b46ce39b4365b06e3639c6b06b6c6b0d730d99ae6366c1b2da6c0dce1b61ce6d0d738074ce98e5d30d74c6ba60366c6cd866b6635b0e5b4e1ae60d9b1b3600
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrlllll part_lrlrrrrllrrrlllrrllllr

theorem part_lrlrrrrllrrrlllrrlllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x79738d8359b8db0db86b67039b1cdb039d61ba3b07368db46b6701bc370de1b700399cc738e6c39c3731b61ba70d73073639b406d36369b0d669cce361b336686e38d366d1d8730d99a7338d803ce2e71ce072e4db872d9b1b41b670e96ce366c3681cdcc39ba607368d9b1cb660da72d3636668371adb41b8d6b36007370e39b870e6d1cdd21ce1b6c9c35ad8e0dad98e874b99b361d039b987374c0399b8e46b9a1b4d7235b41b4cdc358d6cc71b4e873360da6c6b98d60d9b1b61d6c1b8e1b3639b0d6c35b3835b1b61d81b4e370d9c35b31c6cdb06ce37000
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1d2d3b31723969d68ce436a6ad439c6e1ad986b66c1b368f06cd8d9b0d9ad0e5b3360d9b1ad9875b01b398e8db60dc70d9c6cd86d1b38d6cc1ad8e8dc072db1c3a3ccd863666c99cb66c6c30dc71b33687661ad730e1b3636366c3b236673366c1d00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrllrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x6eb43ad1c39e6730799b30ec0e75a1e3b36039d1d68c763b30ecce70741ceb0ec766c03b266cd8da9b436c1cb670e36738741e71335b1b1acd9a35cc1ad8365b361c6ce366c3681b6c9c35b4c36b663872d6cc701cce70dc39a6cd873398396d0da9b51b36a1ae360da6c6d4da86b661ce370d99b36039c73a1ce1b3635b0e6c73606b61ad35a356cd0d9b3a0d9b06ad98d68d9a6b8d1ab668366cd8366c7361b3366c03b899b4d8da6d0d6b06cb69b0e8e67386e6079c4cd731ad1ab5a35cd06cd83666b98da1b46cd8d9b0d6cc00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrlllrllrlll part_lrlrrrrllrrrlllrrlllrllrllr

theorem part_lrlrrrrllrrrlllrrlllrllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x79b716ce6370741cdce2e71b8738381d3c86e35a71b4e8dc36398366b4cd6c71a0f1b5a707372d300d731b86d361b33636371c68da9b46cda1b361b2d9c0d6719b29ab5a35cc366ba0d98dc66c8399ccce61b3369c368d9c6b606ccd671a35a66b68d86b61b363636700d56e38e4c7654734d9c6c6cc790d6b638d3500
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrlllrllrll part_lrlrrrrllrrrlllrrlllrllrlr

theorem part_lrlrrrrllrrrlllrrlllrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x79b731d0736b698e81ce86ec3671ccd8d66c0dd1ad38da71b86cd80f1b7078db3a00da71b1b35b0e5b38366c6b661d6c0e5a6b1b33646cd8e6c35ac35b3360366d6c1ad38db41b359ad8396cc6d1b35cc03699adb1c31aad96c98758e8d66cda1e43a66ce366c3b200e69b8e61e3706e4d9e23c6e072d6c70e66c3a5ccd9b0da1b63369c0dcc6c6f2636c0d99b4d86b661ccd8e66cd81b398db0e6d81ae6335cd1b435b38366c6d86ccd9b03671b361ad986cd8d9b38072d9b1b4369c6e0f266ce366c35cc1ad9c38da6d006e535a8e6c37471c9ad8d730ec371c1b38d3671b86cc1d9c33935b363619d708db61c726b366ce0e8dc600
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrlllrllrl part_lrlrrrrllrrrlllrrlllrllrr

theorem part_lrlrrrrllrrrlllrrlllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrlllrlll part_lrlrrrrllrrrlllrrlllrllr

theorem part_lrlrrrrllrrrlllrrlllrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1b5a6ce6339b1cda1ce80d731d91b4d8da6c35a6c6ccd98d6c0372e4e71ce19d3730e9bc983b1d8072e71c36d88d6e346b986cdc7235cd07336635b0da6c6b98d873366c00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrlrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1dc5da3b439c0e7478ecc1e37073ac3b1d9c0e781b96cc70e96d8c36cb66c3874b99b38703a6e474db483b899b36366c35b06ccda6c3a399cc6d81b9c4cd6c6d1b361cc3666b98d86d1b36366c35b01b5cc74396b638372d98e1d2e66cd8700366c6e37074ec1bad0e70de5cc1e8ec0de86f40738e6d0da36d931ae61b5b318e5b6307368e6e4078cd3ad871c8e66738d0ec669d9b0e3987334eb471c8396c6c6d2da635a1b3635a6c1ae638d9d0e670e66cd871b3636c1b4e370399b1b1ae6336c70e66c00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrlrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1e5d8ed0e0f1b86c7370e1ba6368db931ae60e6c7368399b363686d8e3707933671b361b60d6ce1c6cda06dc36c36d386b6600e69cd1ce1cd371cc39b81cce70d8da6c6e98da1ce39c06b94da8d729b50d99acd86b661b334e99b1ac3666b3600
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrlllrlrrl part_lrlrrrrllrrrlllrrlllrlrrr

theorem part_lrlrrrrllrrrlllrrlllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrlllrlrl part_lrlrrrrllrrrlllrrlllrlrr

theorem part_lrlrrrrllrrrlllrrlllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrlllrll part_lrlrrrrllrrrlllrrlllrlr

theorem part_lrlrrrrllrrrlllrrlllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1d8b4
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrlllrl part_lrlrrrrllrrrlllrrlllrr

theorem part_lrlrrrrllrrrlllrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrllll part_lrlrrrrllrrrlllrrlllr

theorem part_lrlrrrrllrrrlllrrllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x76726ba60db38de51ba8368dc60ecce7870d727473398dc06e5b4e86ba63a1ce9036cb4da63ad91b5acc1e68f3606ce9c1cdc3606d66cd1ba8dd43b61da0d6c35cc700
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.l.r.ok := by
  apply Work.checked _ 0x7b51da1e3c1b39c1b38dd46ea0dcc0db6a6ce0d6b6360db4d986ccd6cc6cd80f6c1b9c1bad83674db00dca6b671c686d4d6d3341e7236b6343b346d9b1b300e99d4e1d33b2741b35b00f4cf1c3b0e5b3a1c1d39ace46b4d366b1b381d35a39c66cc6cc6cd8d981bae0db1d35b036d86cd9a369b3601ad5ca35b2b50ea6b671c8735b33406ea3750ea751b53b320d9b3803b2e7139d473a878f07339c06f1e1e3706e1ec3cc3d86e9b03cc79c074cea743974c35d31ae980765cc9cea36d43c760d9cc0e7c3783e1cf0366e0f46e9ac1e8dcd606e70dcf00db2746d98ec8793a3731b906e8dd0e9d1d3a800
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrllrlll part_lrlrrrrllrrrlllrrllrllr

theorem part_lrlrrrrllrrrlllrrllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1db8dc363e8ed81f1d6c078f00ee7874f06c79d60f3a0f1f003d96cd81ecb66c03ed9c876cd07ac3d606ce9c07e8f0f47837a1b01f8f0bc710fc785cc80
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrllrll part_lrlrrrrllrrrlllrrllrlr

theorem part_lrlrrrrllrrrlllrrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1
  decide +kernel

theorem part_lrlrrrrllrrrlllrrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrllrl part_lrlrrrrllrrrlllrrllrr

theorem part_lrlrrrrllrrrlllrrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrlll part_lrlrrrrllrrrlllrrllr

theorem part_lrlrrrrllrrrlllrrlrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6d8db0dc6e0d9b0e71ce1366c6e1ab58d5a8e572d1ab9606cd8dc1b36366c3670371b86e3706cd86cd8c73398d6a6d1ad4da8366c6cd8366c6cd86cd80dc6e1b85b8e26b6a6ae586d839366c6e11b8dc371b839399b135ab94da8da9b941b8e1b36366c340
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlrlrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.l.ok := by
  apply Work.checked _ 0x1d96cd8733c70d6c399d8e872e700dad335b31ad81b6370db1b80ecd8f1e1b0f8747b60f3074ec1e6c3b4c3cd9b075ce1b03cd1ec73006d6366d1ad878e3786b0d9b606b98d68e5d31ae600
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlrlrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b9e1e3e06c7ad983d360f96cc1bc9b39c03d1f301d98e8dae631e43a71d8e83ac9d1e71b13b21d93a3ad8c740399cc6ccd9a35b30e71a6e3c361b34d9a06d8db0dd1b80ef476837b23b603c78373666b835b31b36366c06e9b33686b6635a6c6cd807d1da0fb236b98036ccd9b0d9b06d6c61b66c6cd8738dc0d73366c3607c9b43cc3d9399cc1b5cc6c0766c713b3623b6334766c6e10eccd6364766c61d9c6c6cc3738d9c3401cb4d9366c6c73637435b06cce71b06cd6cc6b60d730da6c6b66399b3606cb6c6c0e6e1b46e39b60d7301d2f270e5d30e99d93a1d2ec9c00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrlrlrll part_lrlrrrrllrrrlllrrlrlrlr

theorem part_lrlrrrrllrrrlllrrlrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.r.ok := by
  apply Work.checked _ 0x1b666cd8d86cd98d9b0e9c6e638733980e6731b4e35b31b41b636c36c6d80ecd8de1b706c371c6f0d6c1ccf1b06e9b60f30db9367381ada6c0f871ed0db0072e4e71ce0d9b1ad86cce66c366c1ad8d6c39731ae600f35b1c6b635b01bc8d9c6e3607b26cd8d8e71ce1b36036b1ad6c6369b1ad8da00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrlrlrl part_lrlrrrrllrrrlllrrlrlrr

theorem part_lrlrrrrllrrrlllrrlrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrlrll part_lrlrrrrllrrrlllrrlrlr

theorem part_lrlrrrrllrrrlllrrlrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1f66c6c738e783607b4da363c6f078de06c07e43ec81f9a3d360f1f03a9d473c03dd39b06e9cd41f43e06d4d8ed1d00f65b887b2e78406f1ec1b1ce3706b4d7236c0d733b1c39730e99d64e8733a740d9b1b80dec3d60e70e71ce0d9b1cce741ad81ad36c6d1b9ae0d73078e3e1b607593b236b346d9b10ec791da36d301b4da39b00eb4da786cc1d69b46b6368371e1ce0765c9cce7439c35b1b80db370d9b0e71e386cd8369b1b3600eb8e391b5b1cce9d07361a1da67235b3750e9d473b2836c39075a6cc3ad36366c1b30ecb4d986e7473a1d3b06b8e706cc00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrlrl part_lrlrrrrllrrrlllrrlrr

theorem part_lrlrrrrllrrrlllrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrll part_lrlrrrrllrrrlllrrlr

theorem part_lrlrrrrllrrrlllrrrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1caf29c753a876713a8ed8e276641b366c1b30eb546d5b2878ec1c8e57a38f29d9c46f283c8e91cae66c7538ea741b35b0720dc716b66c4e8d5b3636c346d9b10d6b631d1b2d9b3868d6c83a99e53a87664e8ecc9d90366c6c1b5a8e6d43b51b5a8371c1cd8cb95ad8d8e46adc6e1872b94d5ad8da306ce2d9b1b361b3835cce70d0db1b16b6368da706ce2d99b361b301d4f28f943b29dc711ab94ed8e206cd9b0db0371c5d938d6e2743c99ada63a0d9d4c7533b32740e6c6c03b632738e27b13ca1d9ad86e139d86e13cb670e8e4766d1b840
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x1b535792d0dc365ad8e1d1ad9c6c31b8e3698e8e5b3636861ce363671ad83b30d9b39c1d0d9b1b86b6361d986ce3671b360ec81ae93d23c99d989cb4cecc40
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b9355c8d6731acd660d74e83670dc71c8d5cb1ab946cda86cd8d7381cb66c703a5aae563ca8747274a74b93972399a6b3390d9acd68399b1b43666d30371b1b35c1b34d9b06b93a36726b981ad361b35a8dc35a706ad4da8d5ca6ad43671b360dc71b3635b01b36670d5ae2c366c6d35a83a66b58ea8366366b4e86c6cc359a7338d1b3359a1cb4d723969accd06cd8d6c1b3636366c6d00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1b4d8dc9ac399d360d99c6cc6b62ce6706e3635b1ac0d99ad835729ab51b5356a1b3635b035a9b46ad4d6a1b366c1b3636c366c6cd80dc9ad1b4d686e4d8dc9b41b2d3719c3b2c35ac9d2d86b536c5b01ad386b4d68d669acd0d9ad3a0d69c1b33668d6cc36669b38d86cd359a0d99b360d9b1b3686cd8d9b00d731c736369b0e67381ad986b5368d5a9b50e66cd81b3635a6c36c39c6ce1ad981cce70dc3726d1b93721ce39d035b0d99acd1ccd986b4d723669acd06b360d69b1b33668d7306b986cd8d9b0d9b3600
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlllllrll part_lrlrrrrllrrrlllrrrllrlllllrlr

theorem part_lrlrrrrllrrrlllrrrllrlllllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x769c6d383b8e0ecd8d9b0790ed368e78369b46d0766c706da9b51b536a0ecc0eb47666c1d9c6cd83b0799cc3b4d8e703b4d8da9b41e71b00ece19d989d7470cf36384758e8f363613ccd8764769b46e0e80
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlllllrl part_lrlrrrrllrrrlllrrrllrlllllrr

theorem part_lrlrrrrllrrrlllrrrllrlllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrllllll part_lrlrrrrllrrrlllrrrllrlllllr

theorem part_lrlrrrrllrrrlllrrrllrllllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.r.ok := by
  apply Work.checked _ 0x7b30f643c7b0366e0dd2c7368e6e439c35b1d873639b0358d726b61b3635ac1ae9c1b306b6d1c73876d119d2d6cb1d42c1b66698dce31c734d9b0e673835a74734db0366c0db326b9c638d9b1ad8738e741d336c741cc06cd74c71a728dd3868da9b34e70d8d8dd31c686cd6c719ca035a6b46b4d7921e1cab6c71c98f4a8da669ca6cda8db0d9c3c872ad9ad3a1b1c9ca0f2a79520
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlllll part_lrlrrrrllrrrlllrrrllrllllr

theorem part_lrlrrrrllrrrlllrrrllrlllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1d68e8ec4ecce61d91d9b0c3761e31ceb0ecd8703a5a764bc91ae9399d988369b1b536a1b3670738dc3666cd81cce70d6cc366b981b336635cc3669b38d1acd9a0e66cd8366c7361b36366c0d9b1b361ad9c1b36399b3601b2da6c368e67386b660d731c73a0da66b98d686d86cd8d9b0d6ce073366c3a366c6b9806ae536a366c366c6b70396cd8e0d9c6c6cd8da6c1e71b03969cb91cb4e6686cd5b41b363686ccda61b3636c366c6e35a0d6cd8d80da9b46d4da86ccd9b06ccd9b1ad81ce39c399b360d733701ab668d6cd0e5a6b91ab668366c6b60e6c6c6cd8da0d9b1b361b3366c1b2d9b1b360039b1c79c6c33b1396cd8d867670c35ae61c731b33666cd83a36d8703a5a74b4764ba4ecc5e480
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1cf4370d9b0f1b368dc368d987339c370f1a7361b39a0d96b60da9b51b36a1b3635b01ce99cc6c6c39b1cd87386cdc366c39b1cd81ab61cb4d68d5b34366b4da0d69b01b5a6d0ee266d36369b4366ce036b4d86e7138d7346b986ad68d7341ccda01d353726e46d39a1ad86ce1b3390f19d3a36c6d0d8d98da66839ab46e33670d5b0d9b1b1ad381cd639c6c6b61ac6cd743636600da9ad686c6e38e4ce5ad8e1d0da6699b33698e83671b1b38791b38d99ad83b21b3636398d68d9b1b1b36361d980e9d1abc935ad300
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlllrl part_lrlrrrrllrrrlllrrrllrlllrr

theorem part_lrlrrrrllrrrlllrrrllrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrllll part_lrlrrrrllrrrlllrrrllrlllr

theorem part_lrlrrrrllrrrlllrrrllrllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1db1c2ee384f497923ab535b4366d0791d9b1b0c759b935a1b60f23b3636c1d036a792e93c97920f25b3398ec1f24749d29ab535728d9ab50d9b1cb71c0d96b63a06d9ad3a1d1d272e41b8ce3670d966ce0e96c6b1b633635c0d9d89e61b2ccf18e659acc0d9b1ad0d9ab961b61ccd8e0d5a9ab51cae5a3572c1b3635c6c1cd8d8d9b1b3603ac751b2d3970dac1eb311a6b698b46cd3668d9a6b343969d1ccd36720d9b1ad8366c6e1b363a01db17262e974e871c9ca6cd5a8dc399b386c3b21d6b4e87474980ec5af24e8d6c99d989aed3183d20
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllrlr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1bc9393b31e47930d726b439574a9ecb16d35b23ad41ea919e9c28d61ae4cd9a6cd874da0ec35ad35a1e60e94e5cc6c6cd8e6c36c6d81c6ad4ea35a6ad60dad0756a750e343c9d1b5a638729b718b5ab58d68760e940db467ca935973a326ab9640
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrllrll part_lrlrrrrllrrrlllrrrllrllrlr

theorem part_lrlrrrrllrrrlllrrrllrllrrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1d92d3cd8e17923cd8d85d2769b46e0cee38436a6af250e572d1ab946cd6a1ad8d8e9c6ce06cb66c6d06cd8dc366c6b535a0ecd8d81d8b939723c669b38e60d5c74b4d6839c6c6b98371c6b63836a6d46cd86b4d8d69b47336072d9b1b601ab535a8d5ca6ad4366c6b4d8371c6cd8d9b03671b361b3366c1ad9c736036669b338d1b34d668762e4e972399a6b33906cd8e71b06cd8d8d66c6d81b36369b0d9b1b4d83666cd8d9b006e38d98e8e5b3568da1d0d6c5c99b335d3870f20d9b51b1ccd9c361d91b335a6d1b3583b21ab356b436c3731c35c8e6c6c6ce8d9b0dd30771c00d974b4f25a3b31749db1c33b24366ad40
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllrrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1bb3137648e9d1d63c8359ad0e96cd1c69ca733b1355d30e7478c6ccd7183a66ba4e835b1b0db1c6c87cc5ace59d0f2b07a47274a1cd8e70da358e674e86c6c8dc6c6e36706cd366c1ae4d748d9c9b3981b3635a1b356a370d9b1b035731c674a6cd99c369ad8ce0d9b86cd6c0ec7546b6635ac0d9b0d746b4d686d1b301b5a63cc3939535ad3668d86d9b06e9d0e1ca355b3a7436364e51d3b0f4936969a80db17a4b95764c796983a9a0
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrllrr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.r (by decide +kernel) part_lrlrrrrllrrrlllrrrllrllrrl part_lrlrrrrllrrrlllrrrllrllrrr

theorem part_lrlrrrrllrrrlllrrrllrllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.r (by decide +kernel) part_lrlrrrrllrrrlllrrrllrllrl part_lrlrrrrllrrrlllrrrllrllrr

theorem part_lrlrrrrllrrrlllrrrllrll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlll part_lrlrrrrllrrrlllrrrllrllr

theorem part_lrlrrrrllrrrlllrrrllrlrllll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.l.l.ok := by
  apply Work.checked _ 0x75a38e4db361c78c3b19a6d9b0e3983b25a7670ba4762e4f33706788366ce1d1b36c1ce386ccd9b0e8d9b1b60db1c6e06d8cd9c358d9b3871ad8da1d33606cd8e6c399b360d73360d9ae61d8366c6cd86b35b072d6c6d06cd8d9b360db360399ce1b61b35cc1b38f06cd8d9b0d730d9c6cd9b0366c6d86da00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlrlllr : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.l.r.ok := by
  apply Work.checked _ 0x7b23b38d9b036b986da0ed91b66c6cd81b5b360e6cd80dd73073c1bad9c0f46d6c03b38da70766c6cd81b66c6cd83ad81d69b86b68e7036cd8d9b039b36366c1d9ce01e3b33660f2e70760ee61d9b1b4d81d99b360db39803a5ccd9b0e1b62da61d2d66cd870db16b98c1b724d68db64c6b6906cce6731b4368da6c6ad4d6a1ad983671b361c73366c36c0d99d38e98d686d86b4d8d9a6b346ccd9835ac1b3635a6c3a366c6cd86b603a5b38da6c386b98cd731c1d93366c6b98d86d0e5b3619ccd9b0e00
  decide +kernel

theorem part_lrlrrrrllrrrlllrrrllrlrlll : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.l.ok :=
  Work.join start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.l (by decide +kernel) part_lrlrrrrllrrrlllrrrllrlrllll part_lrlrrrrllrrrlllrrrllrlrlllr

theorem part_lrlrrrrllrrrlllrrrllrlrllrl : start.l.r.l.r.r.r.r.l.l.r.r.r.l.l.l.r.r.r.l.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1d8ecd83b36366c1d83ad1d9c1d9b1b360ece039d6875a3873b360f33661da03a676c709d33b63861ba3ad18e791d99b0e80d9b1ccd8e67306b61b36366c366c1b36369b436c39c6ce1ad981b36396ce0d35b1b61a366c6cd86d86cd8db0d6c06d93366c6d361b60d99b361c7339c36836c99b36366b0db06ccd9b0e366c6cd86d01ad3a3669ad835d30e636c71c8d5a9b51b5356a1b33686ccd6c703d255ab356b0d6b4e0e70d9c720e67387386d3a35b06b1b368db0d986d3636a6d435ac39c6c7335a06e38e70e96ce834d6ae1c68d6c6b46b4d68d5b341b361b36370d66c00
  decide +kernel
