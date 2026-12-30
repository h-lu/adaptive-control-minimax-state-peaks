module

public import PeakReview.Proofs.MixedTrace

/-! Mixed root 2, leaves 1 through 17533 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M2

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

def start := Work.root 2

theorem part_llllllllllll : start.l.l.l.l.l.l.l.l.l.l.l.l.ok := by
  apply Work.checked _ 0x7b0d6c359b44f14f15a366cc71ad89ad8a6cd8ad0da6c731cc9ce29b38ad1b33353594d994d665682b5a6b45356a6ad453656cd8cd46ab546cad65386ab54cd6a9856aa6d2d28d95b62c6ab651ad5386d38d15cb4a68
  decide +kernel

theorem part_lllllllllllrl : start.l.l.l.l.l.l.l.l.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad9d1d35c8738e9ad906ccd6b1ab0d9a6d63541cce98d9b4c0e5ad535ab0e70dc60ece68db0d6c6c1cb5a5a0d69ad98ba44
  decide +kernel

theorem part_lllllllllllrrll : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x764bcc939b25cdb1236599accd4d16d2ccda66688d8
  decide +kernel

theorem part_lllllllllllrrlrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1e8d9ce39c1ce39c366c683d86ce71ce0e71cc738dc039b9c365a873731ad80eb9368e9b41ad9873a3a70e63969ad1ab586b530d99b06ce9d1d3a0d9b30da9b4753686b4d68d69ad0d5a9ad41b36363581d8ce71b19ca6a36c674e8d8dd1c70d5a0359a733349ad358d99c9b311ad1ab365aa3a0e7351ce6c1ce4dcc1b39a35b41ad366a8d69b3543a706b4e8cd61b3556cd28d6a3670d47369a39b0e74d1b98366d31ce61ada4db306b3668d5ad50369b46b87526b4e3435d1b635354e67486cb646cd55b4a35a86ad06e4dcc3670d68d5ad46d18d3aa95a4da71a6b64dc8d8d5a872b1cad2b55b4a521b53a8cd635359359b351acd6a874e1b4cd1b31ccd2395a59ab5a8da3352d641ad52d0
  decide +kernel

theorem part_lllllllllllrrlrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1d3a370da9b470d96ad63872e91a3a71b4e8d8738cd99b1ab50d96ad383943aa6b9690d96c9b3274da3364d6991b8399a5768e8e6349aab999a51ad3a1aad54e8e60
  decide +kernel

theorem part_lllllllllllrrlrrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1b36366c39c6e1b386ce346ccd0d9b1b361b36366e0e66c74e0d9b1b30366c6cd1b8d8d366351b36366c366c6cd86cd8d86b340d9cc73346b346b34d1b38d9c3671b0d99ac39c66c6b06cb4d4d539c66c9ab46cb48366cd8d86b661b358d1b35a6c366c39c66b1a86b66335a4d9ac69b33486b35a66cc36c3693666b4d8da61b3586b48d6966b53340
  decide +kernel

theorem part_lllllllllllrrlrrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.r.ok := by
  apply Work.checked _ 0x1f0f986db1ad03e1d8dad03d873678e0d9b1ce1ce39c36701ec39b39c1ce39c39b1ce00f3661b1bc6cd98365a1d99b330d6d274cb50f1ce3366c6c1ccb99b135b1ad871cc80ee386cd366c6b4da06e639c5b58d681b6366ce9c0db6386cb6c6b406e73879c1ba63cc0d9b4da3660e67386cd68738ce663a669ccd0d9cb3960738cd699a0d9e63b0f31e606ce71b06b4da6d0d99b1cb935a1ce39672c0d9b1b1b38d807395ca3666b4d5a8d6838d9cb91b335a6ad46b41b0e66738ce718e669b3435c86ad5a9b4706b4b5c935a1b36368e71c738d86e4dc872d90e666ad635a35a0d6972d926b500
  decide +kernel

theorem part_lllllllllllrrlrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.r (by decide +kernel) part_lllllllllllrrlrrrl part_lllllllllllrrlrrrr

theorem part_lllllllllllrrlrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.r (by decide +kernel) part_lllllllllllrrlrrl part_lllllllllllrrlrrr

theorem part_lllllllllllrrlr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.r (by decide +kernel) part_lllllllllllrrlrl part_lllllllllllrrlrr

theorem part_lllllllllllrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.l (by decide +kernel) part_lllllllllllrrll part_lllllllllllrrlr

theorem part_lllllllllllrrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x7398d5ae4d26b2e5a6a690d9b0
  decide +kernel

theorem part_lllllllllllrrrrl : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.r.l.ok := by
  apply Work.checked _ 0x1b6790e3e91e0f16d70d5b31ccd98743721cd335a9b398b51ad0365b31cad6267d0f83670e761bc0da7469ad34d1b4d8e6369b1ac83a763d11c9b4e719a36473639369ad3546c86ab4d55aa0f19c726ad4d6a1aadc55356a886b5d48e3c785b336626ce6c2d56a91ad3a50794ab59ab454ea655ab4aa0
  decide +kernel

theorem part_lllllllllllrrrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x6e38f38f3607ad036a6dae70da20d9a6d9cd06b3ad06bb0f06d9b360d9c738d6c1e3c371b606ccd6366c6cd036cd61b34e71b0f1c6d8da0d9a6b36036c6cd6c1ad4f1c6b4c359ad07635ad0d69b2d441e39ad98db03c735ac6d80f1ce61e3a435b331cdc39c336c71cc6c1ad663671ce19b34d8d81cdc2d9b18ec71b631a6b48d699ad31acb64d203e2bcc721ccf0e716d8d9a39a1b8d8f1cd86d35a06cb641e36ae64872f18eb235b366c2e6691cb65a641cbd1c399b1ae60b669d8e3985b3688d5a3a69d3479393a9a1ab585ab4d356359a9ab1ab530ba474ad0f31e1d316e668e8ba646b4798e4e9a38d992d9a6ac6b4d46c5aa8d55680
  decide +kernel

theorem part_lllllllllllrrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.r (by decide +kernel) part_lllllllllllrrrrl part_lllllllllllrrrrr

theorem part_lllllllllllrrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_lllllllllllrrrl part_lllllllllllrrrr

theorem part_lllllllllllrr : start.l.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_lllllllllllrrl part_lllllllllllrrr

theorem part_lllllllllllr : start.l.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_lllllllllllrl part_lllllllllllrr

theorem part_lllllllllll : start.l.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_llllllllllll part_lllllllllllr

theorem part_llllllllllrll : start.l.l.l.l.l.l.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x736cc39b66c0dc6db036731b34e61ccd8d731c39b1b86cc7339306cd98db1cb4d80ecc676631d8d3b1a1cba4e5c86d99ad3838db31c39ad38d6a6c1b1b668d839726d8cda603746b4d65aa1b686da360d9b31b363586d371b1ac366c6b4c1b4d64db31ad8d06b334d4d9c74c6b1cb31b33343569b2d34d641d8cd3b1a6a3a5a72d0e59b3346ae506d336a935a0dc5738a6b4d68e356b46236673a3346ccd46d8db0e9b43968d9ac6b47386c36c71a6b1cb306b68d35a6b46b41b698e398e668dad4da1b91b6386ce3436699b4d8c1b2b539996a8d56b28d56cad1ab541ab34d59a6a368d5ab1350
  decide +kernel

theorem part_llllllllllrlrl : start.l.l.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x758b6b267236751cd66a1b3686b4db0d69b0e6731ccda63986cd8d68d6703666b4d906b4d9b2636731ad1ad36634366b506d3355b29396d20ee2d237871e38e6d3435d06d4d5ab50736c6ceb41ce1b68d6b4390db1ad986ccb596ccd235aa6ad5406cad69b6853a96355cca6b34b06b58e3694db1d1b635a1b361ad336989ad28dad28d99b8da1b1b349b4a6d35a366b46ad43668e66935a51ad2b5a50da5b20
  decide +kernel

theorem part_llllllllllrlrr : start.l.l.l.l.l.l.l.l.l.l.r.l.r.r.ok := by
  apply Work.checked _ 0x7c36d683c7839b727336611b6c83717b0e96ad688e8735b3133b2732b59a691b40dda1e1ed09e36d366839c36d61b5a39b3078e41b5ce1cd9c0e6d1cda36d0373686cd9c0f3361b99a36b07636c35aa741d39c39c43732e61b2cda69c1b4d6b06d371e0d9a6cd1ad46ccd4359a9b1b46acd343731b346cc81e8b5c4ce953a65a6738a8d996a66ce2a72cb54cd66540d9d4dc99b488e761e1e1b335cb534d43a6d9072cdb15ad8a728db159ad8b4b6653556072bd871d298e9729a9a7635398d5a9935695354356a6ad40
  decide +kernel

theorem part_llllllllllrlr : start.l.l.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_llllllllllrlrl part_llllllllllrlrr

theorem part_llllllllllrl : start.l.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_llllllllllrll part_llllllllllrlr

theorem part_llllllllllrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.l.ok := by
  apply Work.checked _ 0x77b07c1f3398d9b03d69b40f99cc733981bad35a03d9b07c1ecd8376803b8ecd86e66c0f1cdad03761e1b6c36c1ba38dd86d803c771c7339c36c03c71b4f3a1d1b97272d037383c7a1b59b31b43ad4c1ce3a70767383ccdb1c0dccd36668d686d66ad1d03a7691b693681cce74606d369b9672c366c1d1b363639d1ce1b30c0
  decide +kernel

theorem part_llllllllllrrrl : start.l.l.l.l.l.l.l.l.l.l.r.r.r.l.ok := by
  apply Work.checked _ 0x1f1f6073d81eb46cdc6e1b58dac03761b5a399ce39c366b1b35a00f738739c0db4da81b8db8e70e71ce06d6a6b5006e8db360eb61b398d9c6cc0e747366b40d9b369ad46cd8399ad360763678e0d99ad4d9a8d9b06ccd9b1b01b36c6d0e786d68d68036f1bb01bc718de1e36da1d0dd83b1cd9ad0736c1d36b4c01e4f279c78d843e176c3b36c09e674c372e91b56ac11d9e36e02e6e8e741cdb1b359a04e6d3369873a5d236acd660836d1c6b6346dc3c39b1b8e872d8365b4c72d1b363606e6b461b69cda0dad8366b3686d835acd635a1b91b5a630db1d8da6cd0d9b1cce4d81b39b46b506ce3a6cd61b3359835b6381b3666cc6b436b48d6b4c6d039b519b8d6a300f3787380
  decide +kernel

theorem part_llllllllllrrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x776da0f0f6c1f07b0e03e5a836d9db0f419b8dc3366cd180
  decide +kernel

theorem part_llllllllllrrr : start.l.l.l.l.l.l.l.l.l.l.r.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r.r (by decide +kernel) part_llllllllllrrrl part_llllllllllrrrr

theorem part_llllllllllrr : start.l.l.l.l.l.l.l.l.l.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r.r (by decide +kernel) part_llllllllllrrl part_llllllllllrrr

theorem part_llllllllllr : start.l.l.l.l.l.l.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l.r (by decide +kernel) part_llllllllllrl part_llllllllllrr

theorem part_llllllllll : start.l.l.l.l.l.l.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.l (by decide +kernel) part_lllllllllll part_llllllllllr

theorem part_lllllllllrlll : start.l.l.l.l.l.l.l.l.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1ab4d56a8d5ad0cd64b55ca9aad946b4e86cc6a4d55aa8
  decide +kernel

theorem part_lllllllllrllrl : start.l.l.l.l.l.l.l.l.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad2b66c6cd8726cd30d656cd8d6c34d643a71ad46cc6a6cc73356366353660d56ad1b51ab50e664d9b1b361b386b26cdc370d91b362cda6d1a6a1ccd98d68cd9b1d18d695b358a1ad8d6b0d339c6698d56ca8d69ad1a5ce3634c6ab5941b4ad46b23cac66cd352d49a96b4ae535a2d656aa7128
  decide +kernel

theorem part_lllllllllrllrr : start.l.l.l.l.l.l.l.l.l.r.l.l.r.r.ok := by
  apply Work.checked _ 0x736369b1cd834db1cd86cd8e6c1a8e6c6b4d617358d69b0c366c6ccd1a6cd8d63669b0d46cb64b66c6cc60d9a6cc69b36366346b358b671a91ab52d99a9a365ab20d66c56cca6a6b2b54d61aad4cd5a9835a64db1b361b34d86c9d39b0d9b0d91cd68d8ce6c51b36366c35a6c3664d9b1b361ad86b88d69ad1b31a6b35a28738dc3670d4dc6c731a8d69c56d38a3999a9a9b3335351b332d66941aab55356a86b4e88d5a5ad26b47496b2d56935a28
  decide +kernel

theorem part_lllllllllrllr : start.l.l.l.l.l.l.l.l.l.r.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l.l.r (by decide +kernel) part_lllllllllrllrl part_lllllllllrllrr

theorem part_lllllllllrll : start.l.l.l.l.l.l.l.l.l.r.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l.l (by decide +kernel) part_lllllllllrlll part_lllllllllrllr

theorem part_lllllllllrlrl : start.l.l.l.l.l.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x6b99a2da8d4d9d33a63b19b98d835ad26ccd9a60d69ad1b5a0768b43ad264
  decide +kernel

theorem part_lllllllllrlrrl : start.l.l.l.l.l.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6aed1b668738398eb49a8d6ce61ab66cc19ac7339698b43bb06cb591dc366c86b65356ca1b636c6ce71ce0356b48e7366cd81b2d64365738a6cae7141d35b0d9c6cd839727334371b386b9366c0d66b1b34d686cd36366359a1b36366c6b0d9b46cd8d8738d603972733661ad1ad366c3686ccd98d66c3598d9c6b31ccd6872d360366c6b4d9b06cd8d9a6b41ad361cd9a366b0e5a6a1acd9a6b0d9b30d6c6366b4d86cd86ccd8d072dad13669ad335a60d68e5cb4c738d5a86b0d66b4cd86b586c9acd699b0d66b436901acd656b28e36b460dc5b26cd68d8d69cd46c2738b59369b45ad35a3444
  decide +kernel

theorem part_lllllllllrlrrr : start.l.l.l.l.l.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1f1339b8e70747990e78d871e646e533a837319b38739c3a74e6c0e69cda0db6366c1d368db1b06e366b1b360d9c6cd87339c1b36366c06db1b0d9a35b61b635b06d35a356d00f361b61b69b0e671b381b9b0d39cd8686b94d968d5b331b363359835ac69accd6635a5a01ae71b138d72d35a389d0f4ca66d65a4c0e9adcd86ce11d4ed284
  decide +kernel

theorem part_lllllllllrlrr : start.l.l.l.l.l.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllllllrlrrl part_lllllllllrlrrr

theorem part_lllllllllrlr : start.l.l.l.l.l.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l.r (by decide +kernel) part_lllllllllrlrl part_lllllllllrlrr

theorem part_lllllllllrl : start.l.l.l.l.l.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.l (by decide +kernel) part_lllllllllrll part_lllllllllrlr

theorem part_lllllllllrrlllll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.l.ok := by
  apply Work.checked _ 0x6b358cd672b46359b19acd630d66365b4c6ad918d656b34a6b466b54e30
  decide +kernel

theorem part_lllllllllrrllllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1ad69c35a71ad93836b6387690e67235a746b4cd727435ad306ad35a5b21cb959cb9351ad583ac1b9336d260e69a6a6ba4e5d23d26366836cc74679389b663a3a4ec99a1ab1b3570da372b49b0da71b63839726d0d699b26a3a719b474b93cc1b361b334e668cd5b34d1d435d21acd3366c73861b536a3396a6b4b54635d3d2886b5335a4d696835956aa86ab3396c967529ab52ba510
  decide +kernel

theorem part_lllllllllrrllllrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.l.ok := by
  apply Work.checked _ 0x1cadce1d18e56b668e8e4395d29cae50d9b8dd06d9b069ba370d69ccb5a586d8366c6b58d8369c1b363a71d36835b34393ca6e51d3686d8e2e719ad31ad1cc3b1c5b34d8ec7035b1adc81ce34d5a6e1a1ae746381cb9368b9694d695ad283729d19b638b66cc6d13695ad4a30
  decide +kernel

theorem part_lllllllllrrllllrlrrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1b638e63974c372790d671b0d59b2d1ad1b8cd698d686b638d726c1b2d6c4dad21b4b36360
  decide +kernel

theorem part_lllllllllrrllllrlrrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.r.r.ok := by
  apply Work.checked _ 0x1b3635c6c7334366cd350e6e39c1b60d6ac6d1b366c6b436cc0d9ab1b46ce5c8db06d2d6ccd46d6035acc6d1ad98da1ae91d2dac7437483976386e61b93a1b38e61acb5a6b0d6b4d0dac9b64366c7381b938d8d98d9c6c6cc1b9c4d76388d69ab4369c5ad2e46d8d8cd9b1ac6d8e06cd366c0e9d1ad86b635b0da072d353a6731ad0d59ccd350d671b4ce637486cd986b2d4d63669b1e33935a1d339726c0d9b341b398e359b361b01cccd4e719a366b0dca746b8d872cd96d8e0de439c6c1ccd3719a0d9acd1b46e4f48e70e668d96cd361b5a68764ec8738d83659b33406b4cd698d6b0d99b31ad0d6cc746b9360d6b1b1ab3535a1d2d5a9b00
  decide +kernel

theorem part_lllllllllrrllllrlrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.r (by decide +kernel) part_lllllllllrrllllrlrrl part_lllllllllrrllllrlrrr

theorem part_lllllllllrrllllrlr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.r (by decide +kernel) part_lllllllllrrllllrlrl part_lllllllllrrllllrlrr

theorem part_lllllllllrrllllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.l (by decide +kernel) part_lllllllllrrllllrll part_lllllllllrrllllrlr

theorem part_lllllllllrrllllrr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1ce39c371b58db073b1d06dc36c1ad8da374c6e6035a6b98da369b4360dce1b3a707386b935d30c6cd7386c366cc366c6cb5361b35839b386cd86ccd9b0d9b036d4761ad68ec1e8e36b47035a66b98d686cd726d06d63a36b470e99d8c06d368cd4da66cc6ccd986b4d686e4e8d980e669ba6368e70e5d306b4e59b0739c36c39c35b1b4636c6c6cd6361b3661ccda635a1ad698da35a6c0da6d19a9ad38e4d6036d46da1b3b1c5b3935c88dad06da38d6738b69475035ad35c8c6d35b26b46b93681b4da1b399c9a8d9ae93686b3353699c8369b3606b5a6d18d9ad0da6c366b6635a8e9d06e4d69c6b5381ad3606e9968e35cb935a2d691d436a66d395d28c0
  decide +kernel

theorem part_lllllllllrrllllr : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.r (by decide +kernel) part_lllllllllrrllllrl part_lllllllllrrllllrr

theorem part_lllllllllrrllll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l.ok :=
  Work.join start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.l (by decide +kernel) part_lllllllllrrlllll part_lllllllllrrllllr

theorem part_lllllllllrrlllrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad998d36a4d66ccc71ab59ad19a30cda5c93969ae474cd39721c6ad4d6a3599b26ad64361aa72b52d56a9274cd69363a66d26d0ce5c9ad1ad31b51ab53635a4d186b68ad69b45a2d35a56aa1aad5350
  decide +kernel

theorem part_lllllllllrrlllrrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.l.ok := by
  apply Work.checked _ 0x1ab68da6749cb5c983569b2d0d71acd4d58d59cb4c1d683699b57430d6d325b9699272ea4399b386b6c706e1b926d335a6d0d6cd8d8396d31d9835b261ce2b9c691ad4da2e52da671b4e386ad985b35a3624e556caa0
  decide +kernel

theorem part_lllllllllrrlllrrlrl : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6ce70dce0ce71b386c366c6cd8738dc6e06cdc1b4d8da6d0d9b1b360367386e70672e626cd8d9b0e71b8d83670d96d386c0e6c596d8e6c2e7126ce2cb66c6b585a90db1c5ce371b0d9b360e706cd9b0db0e4d9b1b36366c1b339c7381cb71b0dc81b98e2d6cc79135b346d16b698ea3906cdc36d1b5a0e71ce8e6e5039c371ad3d21b35a7906adb172a36a8733983a7474da1ae4d72396c9cb6606e370dce26e51aec7135e38c06cd9b0dcc1cb5396d9c2396b1b6c60e5a72da472d3748371b3619b334e1b35a38d669b07334cd4d9a71c0d9ce1ad1b368d80dc71b5387336c61a6b58e3931b4da8d9b0d966ccd61ad0dc66b4d6c2369c3569acd869ae49ad00
  decide +kernel

theorem part_lllllllllrrlllrrlrrlll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x1b38d6b4e1d0d6c35696ad531b4399cc6c6ce70d835a6b4d3935686d86b95ca6361b366c38d9ac6c0da66d31ace5a368da60ec9c731ac6d4b4d86b34d99a1ad3639c359c6d368365c9ad90d66c3599b334746ad631ac366c6c69b38d8d06b358da96c74b1a9acc0
  decide +kernel

theorem part_lllllllllrrlllrrlrrllrll : start.l.l.l.l.l.l.l.l.l.r.r.l.l.l.r.r.l.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x1cb4d4d5a39726b0d69ab1ad366c1d91ad636b60db359a06cd366c3a3a761db01acd69b30e39b5876836cd19e8e06acd34d9c6c6ad46b4d0dacc3599ad34d8750d5b33466b520
  decide +kernel
