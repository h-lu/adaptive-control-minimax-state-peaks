module

public import PeakReview.Proofs.MixM4.Part0032

/-! Mixed root 4, leaves 647690 through 667268 of the proposed subdivision.
The unsigned trace checks both children even if an earlier guard could have closed their parent. -/

@[expose] public section

namespace StatePeaks.Proof.Mesh.Fast.M4

set_option maxHeartbeats 40000000
set_option maxRecDepth 32768

theorem part_llrlrrrllrlrrlrrlrlrrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cda366c39b360e6b4d85d89b3698d74c0d59b4b66c46ccd56ad35a06d35a366d41acd99b0d9c66e1cd835a7363b072ce668dc0b6b45b4d89cda2da9b10dacd686ccd9c3666cd819b66366d360c0d9b31d1b31ad9b0e6cd81ada6c6d0e8db66c1d835b49ae4b711b363369ad21b35d2366cd8d00
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x1aadad1366c5d35a23731b1c9ad8d69ad0369ab6b11b366c6a8369b4d686ce336386d4d9b60d5b334616d2d993716d4c86d9c8d9a9b3586ce6c0b6b3586cd8435b19b6362d5b2d06b5ab186b358ce6c5b636c2366738b4d68d6ac07362da99366c5a8d9b16c9ad58d9b10d6b1b63616b36668e27362da991cd8b6a71369b16c80d69b4d86d6b07646b3366d360dcc1ae4d6972366d3690d9ae46cd81d2dad631c36ac6cd89b6a1b6a31ad2d936ac6cd88da6b49b6a00
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrrlrl part_llrlrrrllrlrrlrrlrlrrrrlrr

theorem part_llrlrrrllrlrrlrrlrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrrll part_llrlrrrllrlrrlrrlrlrrrrlr

theorem part_llrlrrrllrlrrlrrlrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1e59c6cecd81ce3b340ecd9c366cc0d9b46cd878d9b06d694d731ae603969d71ac1b58d8ec36635b361b66c03ce38d87669b361b366c07a6db381b83acd9b4366ce01bd3343969e6746b00e9ab3669365ad89b2c66b5356a21db1b60e8e6cd86d5a8c1bce19ab9c3566a90ecd9a3673071d6b46d60d80
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrlrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrrl part_llrlrrrllrlrrlrrlrlrrrrr

theorem part_llrlrrrllrlrrlrrlrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrrl part_llrlrrrllrlrrlrrlrlrrrr

theorem part_llrlrrrllrlrrlrrlrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrrl part_llrlrrrllrlrrlrrlrlrrr

theorem part_llrlrrrllrlrrlrrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrlrl part_llrlrrrllrlrrlrrlrlrr

theorem part_llrlrrrllrlrrlrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrll part_llrlrrrllrlrrlrrlrlr

theorem part_llrlrrrllrlrrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x6cd98db3436c70d9b1b47383b137a46e86e7906cd8d86b4d6a3665b326ce2d9b10d9b46b41ad8ec0d9ac9b59a46da6c3b06cda8d9d81b8d9b0d9b0749ada9366c5ad36708dcc6c69b363671b24366ada46cd9b1a0d6a6b51ccb6c713996b63886cd8d69ad40db1d036cd1726b535a8e46cd8ec1ba790e36635a6b91b634d36c691ad355aa0d9ac6d81adcc6c3ad3583a6d0d7336366c1ad399b4e03675a1b1d668ec0d6c74366c674e35c366c6c91ccd366c399b1b368d9b0db3601b368d9acd9b01b38b59b135a716cb93688d9b361b869b36366c36c27366d0d70d366b46cd686b66c10d69ad46ccb67136716e70d881ad8db00
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrllll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.l.ok := by
  apply Work.checked _ 0x1b6368
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrlllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad35a35a6b4365ad35a0cd9b1ad84d69ad1ad35a1cb5a6b419b3635ad08d69ad1ad35a1ad35a35a6b419b4d68d69ad09ad35a359ad0d69ad1ad35a0cd69ad1ad35a84365c9ad19ad4d689ae4d68ce5b272d911ad35a366b435b360cd69ad1ad684d69ad1ad35a1d8b5a6b419ad356a3696ad420
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrlllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.r.ok := by
  apply Work.checked _ 0x1aec4d68d69cb4371b16b4d6836b61c6cd8d9b0d9b1b360736b43706ced0d9b1b361b36366c0e9ad35a35a6b601356b46e946b5a36b906f0d8b5a6b43b1cd9b41bc16cd88369d1cc6cda3661ad35a35a6d0dc5b4d681ada98d69d1cc6b4d68da700d96c976339366c6c6cd826d68dad0db16d683ad19ccd9b0d6cd81cec361ce35cc6e60e6cd66b8046cd8d9b0d9b1b360ec5b26b0dac71d68e86b4d68d69b436716d35a00
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrlllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrrrlllrl part_llrlrrrllrlrrlrrlrrrlllrr

theorem part_llrlrrrllrlrrlrrlrrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlrrrllll part_llrlrrrllrlrrlrrlrrrlllr

theorem part_llrlrrrllrlrrlrrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.r.ok := by
  apply Work.checked _ 0x6cd8d9a36c70d69b46b4e86ce2da741b39c366c0d9b1cc74e8e9d0e9d1d3836731b360366c6cd86ce70d9b06b36366c359c6ce0d9b1b361b366c06cd8dd86c3674731ce8e741b36366c366cd803672e4d686d9b1b2d81cb69c396d381acd8db18e74738738e706ce70d9b036731d33a63a6730d9ce1b600e5e531ae60
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrlrrrlll part_llrlrrrllrlrrlrrlrrrllr

theorem part_llrlrrrllrlrrlrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1cce8d8db361b0d9b1b2d9b43960e5b26d1b2e7139686b4da365ce89b2d90399a6cd86e36371b0d9b46cd86cd8d9b01ad8d635cc6b4365b26b1b4da2d9b1396cd880d699acd9b06ccda6c3671ad93606cd99a738dc0d99b4d86b34d726b403a672b4f3886ce9c0db361b19b368d9b0db360ec735685d5a891cb4d9b0db19b31b36366c36cd80793b3836d86c63672d366c06cb363359b1359ae45b3589b62da466b4b664d95a88d9b1b1b363619ad8d8d9b1b09b4da369b4369b46cd836366b1b3586cd6366c10f2669ad39335a51b636336c6c4db361b1b1b66c36206b636c0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrrrll part_llrlrrrllrlrrlrrlrrrlr

theorem part_llrlrrrllrlrrlrrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x6cd8d9b0d9b1b360b6b275a1b69b43b06cea39d81b4da37326d439c6d4da06d3835ad1b5a1ad8b6b41d68e366c39b3b186da0ec9c6c76336740c35a6d1ad3a1b362d69d06da6c3ad8366c6cd86cd8d9b039ac6b4d999b3078e6ad980d9d86ce3670d9c6ce06d670d99b31b36366c02758eac3ac750e6cd99b41bc16b935b1686d9d8e0db60b735b06e103671ac5ce3a39c70d9b361b30e46d8db0db60ba66c73361b39c366c11b2e4d723a669b363639b0723ac751d2ea1cce7436e61b8399b1cec0835b2745b2d936c89ad3a2d96c9b6446cd69ad0d96e0cd69ab586cb56b04da6b4d686b6c19ab4d66b0d96b35821ab54d5ca8d6c9d16cb64d689ad3a2d96c9ad91035b1b60
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.l.r.ok := by
  apply Work.checked _ 0x1acd6397389ae710dccb6365b20d9d38e98e9c74c1b669ad035a5b3626d9b1b611b39731ad0dad35680d69ad1cadb1c4d96d8e21cd8da6d0366c760
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrlrrrrll part_llrlrrrllrlrrlrrlrrrrlr

theorem part_llrlrrrllrlrrlrrlrrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.r.ok := by
  apply Work.checked _ 0x1ae63639366c738dc23666c6d9b0d86ce9d1ce1ae60366b3635a46b3366cd80d5ca6ae646d8e2d9b1b136716cd8db086cd8d6a6b940d9cc6d83749d94d9d386d81b36364e4dacd619c9b356c8dac369b06b98e81b66c363ad368366d1b361b3635b07366c6cd82e6d44eb51606ed8e835d4e90e9d731d06db0d8ed3806ce2b6714dc6c56cdc366c28e66cd86e1a6cb66c3626cd8cd69aae5435b30d366b16ad365686d8b5910d5aa6ab9946b935996b4c81b358d6c0
  decide +kernel

theorem part_llrlrrrllrlrrlrrlrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrrrrl part_llrlrrrllrlrrlrrlrrrrr

theorem part_llrlrrrllrlrrlrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrrrl part_llrlrrrllrlrrlrrlrrrr

theorem part_llrlrrrllrlrrlrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrlrrl part_llrlrrrllrlrrlrrlrrr

theorem part_llrlrrrllrlrrlrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrlrl part_llrlrrrllrlrrlrrlrr

theorem part_llrlrrrllrlrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrll part_llrlrrrllrlrrlrrlr

theorem part_llrlrrrllrlrrlrrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.l.ok := by
  apply Work.checked _ 0x738b4d36a6d45a9ad935b23435a66d4e8b536c9d1a0
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.l.l.ok := by
  apply Work.checked _ 0x6b358d5a6ad435a6b4d68398d9acd61b35ac18d66b1ab535a1ad35a6b41b1b359ac366b35830e55ca9ccae651b2d935b23365b26b64635c6b466cb64d6c8c1ad4d5a8d57329cab9941b3636c1aad355a35a6b645a6b535a2d0d69ab4732b539966a0e1aad5355aa366c6b619b2d935b231ad8cd9b1ad860d5a9ab51ccaec65355cca0d9b1b60d569ab46d935b22d369ad1686ad4d5a8ec7166a732cd41c0
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.l.r.ok := by
  apply Work.checked _ 0x1ab4d5a39966a9ccad50d69ad1aad4d5a8370d69ab51ad355aa13569ab4732b53656a1ad35a356a6ad41b86b4d5a8d66ad42365b361b2d91a6b6356c89b58d6c336c6b6446b4d68d6a6cb435a6b46b535a0e9b60d5a9ab3586b353569ab418d5ad1b5b1686ad68d6b907386ad4d5a8d5a9ad35a0c1ad8db0b36c76198d69b466d8ec330d96b4d686cb66c1d31b2d5a6ad0d96b4d6831b4d5ad0d6b58398d96b4d686cb5a6b4181b5a366c1ab539672c3566ac7370b39b45831b36366c336c6b644d9b19b4d6c23669ccd86e86acd63569cb3609b4da35b60d5b34435b1b61763b0a6ce2db1d11b3636730e4d96b4d686cb5a6d0635a6b46ce98d9cc3036c6cd8356a72cd61ab35637459b8b060
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrrllrll part_llrlrrrllrlrrlrrrllrlr

theorem part_llrlrrrllrlrrlrrrllrrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.l.ok := by
  apply Work.checked _ 0x6d9b1b360f43ab5a1366cd8d96c1d9b07669b360e0d99b4e1b3367074e1b4ce4da71b63839b609b8dc3666cc6ad9c11ad4da366d89b835a9b46cb536c83969ac5ad3626cdc38cb716c9cb443a71d3a1accd635a6c72d3406cb670d96cc393a66ce1d3369c1b3636c18d71ae46b4d9a3b1d830d6a6d1ad4da1b38b5a9b41ae70ec36366b61e1ad0da6c6c6cda6c3b0d839c1d3a8e9d0da6c5ab535a1ccd8b5b26d100
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1b363b360d9b1d8366cd86cd0db1d0d9b346ccd9b3606cd8d9ac1b35a8d9b360636c66d98c6d8cd6b186ce1ad368d9b61e0d69b46cd36c0d9ad1b360c35b36366c1b361d68e661b66c3639b06cd98d9b06b4cd6c6cd836cd8366cc6c35a6b4c6b4d60e706b39c5b23365b3626ad68ae50d6738b6466b366c66c8c36c6d8738736386d3634d9ad60d69b361b681ad35a35a6ad41835a6cd361b3638e70d9b1b06d38da70db1b0d9b46cdb06cd8d9b06cd8d9b01cba70e1b5a35b1d83969b358d4763a0db319b51d8cd86e386ccd6ce0dad35a0d9b1b0d69acd61b366c0e700
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.r.r.ok := by
  apply Work.checked _ 0x1d33a6399cc399b1b35a1ccd8e61d88d9b1b4e369d0e65b4e80e669ccd86b5356a35a6d9b10da5b35a06db271d70e1b4e8ec9c03596cd98c6cd8d5b46ac61b36366365c9ac35b1d38e9c397300
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrrllrrllrl part_llrlrrrllrlrrlrrrllrrllrr

theorem part_llrlrrrllrlrrlrrrllrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrrllrrlll part_llrlrrrllrlrrlrrrllrrllr

theorem part_llrlrrrllrlrrlrrrllrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.r.ok := by
  apply Work.checked _ 0x1ab58d8b66c6cd8731366b16b3668d23671ab866cd366c36c7831b358d5cc6ad460d69a6ccd8d87335a6cd8686c6cb99b1cc4d9b16b3668e620d5b31d6386e9d075c71b383ad41b363c8d69d8ec0db3361d99cc06d8e339936719cc8d9b1b1b1b33631ad8db0e6366c6cd860e65a732d46ce33998da6c66d8db0c07335a9d1ca9d3a39c43672d3680d9ac6d8d62739b06b6365b1b2d90ecd81b362d6c64d9b362366c6b63589cda6b406ad68cdb1d86366d368c36356cd1cc66cd8d9b0e709b362d66cd190d69ad19d8ec8c73369ad861b1acd9a39c366c6cd87383a69b34d9b0d0d80
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrrllrrll part_llrlrrrllrlrrlrrrllrrlr

theorem part_llrlrrrllrlrrlrrrllrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.l.ok := by
  apply Work.checked _ 0x7a8aeb36685c8d69acd86b365b06e1d4dad0e1b4cd698da66b53a0d5ac6b2d51366e1acd96c0d99a6e4d8dc61acd636696b4d074dad00
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x6cb935a3969b0d9ad68786c6b68b6c4e5c8336669cb4d8e661c4d66b1ab46ad3568d69ab41ab58d65a88d6a72d1b2d3686d2b6c535a8d9b1729b5a341aab66939995b3286b3399ac6b50d66c6cd2d66036738761b66d0f06cd36c366d36879c06cd66b0d9b36074e86cb4d9a369b1b0d69ab46cdb0d36c6d80dad1cd6826b35a359cb435b19acd96839c3699a9ab4da3671c1b846ad68cd66b61399b622da996b6629b362e9435a6b6361d66b41ab9616ad8d8d9a73386399ad988c369b1b1b8c6cd8d36c6d8366d86e06d68d9ad06366c5b1cad1b5a335a1ab64db15ca366c5ad61d2b6c41b32d66c3671b1733220
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.r.ok := by
  apply Work.checked _ 0x72d399c8d9729b646cd9b136e06b54d6a365ca739c40f3393699d3037356cb50f0f1369b63626d5ad41cd66cb43c07ca0e99cc74ce986b535a8d6ca6b4369b45ad94d6a06d3699b4e1b4e35a7406ad68d9c5cc9b69b11b3731b136b35681ccb65365a35b1b49b56a6b500f633c4db271d8e00
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrrllrrrlrl part_llrlrrrllrlrrlrrrllrrrlrr

theorem part_llrlrrrllrlrrlrrrllrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrrllrrrll part_llrlrrrllrlrrlrrrllrrrlr

theorem part_llrlrrrllrlrrlrrrllrrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.r.ok := by
  apply Work.checked _ 0x6cb6365b235a6cd1ce18d9b1b2d9355b20d9cc733986ce2d6a6d0d996d3621ad8d9cc6ce60356c6ad466cd366c39c26cd6356a6ad4473398d9730d99ccd86cce66c1c8d9b1b2e98d9732036731b3986d8ec1d5a3ab4386b6370da76186c6ce3c4da71b63836c6cd8335a69b31ad35a3969b071396cd872e919acd99ac321b34d9b0ead1d4374ec0db26d1ce1b4da39c0d8da71b4e1b4e369c1b36366c1ad4d68d69b435a6b46d36836d1b60738d9c366c369c6d31b4e369b41b81ad036d35a1e1d69ad09b8d6c6ad43b0db36366c1e06d8d62d6d14d9b1b62366c6cb986cd589b636b035ad196d36c326cd8b5b4646cd8d5b0cd69b39864d9b1b4d5880
  decide +kernel

theorem part_llrlrrrllrlrrlrrrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.r (by decide +kernel) part_llrlrrrllrlrrlrrrllrrrl part_llrlrrrllrlrrlrrrllrrrr

theorem part_llrlrrrllrlrrlrrrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrrllrrl part_llrlrrrllrlrrlrrrllrrr

theorem part_llrlrrrllrlrrlrrrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrrllrl part_llrlrrrllrlrrlrrrllrr

theorem part_llrlrrrllrlrrlrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrrlll part_llrlrrrllrlrrlrrrllr

theorem part_llrlrrrllrlrrlrrrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.l.ok := by
  apply Work.checked _ 0x1b64e36c9d1396d93a0d96ce26cb646cce96ce27a91b0d974cd826ce635b0e65b94da26cb9903729c6b64e8d6c9b44e96ad93a80
  decide +kernel

theorem part_llrlrrrllrlrrlrrrlrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.r.l.ok := by
  apply Work.checked _ 0x1ad4da8db27435a9b46d3a0d9b1b360d95ad358c9b2d9b146cd8b59ac64d96ca1b2b66c5356ca356cd29b2d941b366c366c0e99cc6d33a61ad8da1b2d94d6a35ca6d90d5b29ad46ad535b20d9b1b36036cc7476386ce8ec706cd8d9b06cd99b3468d9b1b4c366c6d86cd63986cdb1b6035b3631b2d91b3635a6366c0d9b361b3607334e6730d9b1b60d9b26d86cdb1b0db06ad935a3669b606cd8d9b00
  decide +kernel

theorem part_llrlrrrllrlrrlrrrlrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.r.r.ok := by
  apply Work.checked _ 0x6cd9b0db0dad361d835729ad91ad9b0db0366c6cd836996b6366c31cd8b7186cd8db0d9a6cd8730d9b1ad8d681ad8ad9b1b2d868d5b3630e66cd366c346ce2d6c606cd9b0d9ac0d99cc6d33986cd8db06cd936c366d8d86d835b26b51b364db0366c6cd80dad368761d5ac386cd9b0db0dacd8706ce70d9b06d8d8d9a73361d8e0d9b1ab98d5a0e66c6ce61b36366c3666cd81ad399ce1cce700d99b36366c3986cd8d5ac61b3636c3669b346d8e0d9b1ae63580d9b1ad35a1b366c06d4da36c9b0e666d360e71b6361b69b06cd9b1b360dacd681b364db38366d8d86da6c06cd9b0d9b00
  decide +kernel

theorem part_llrlrrrllrlrrlrrrlrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrrlrrl part_llrlrrrllrlrrlrrrlrrr

theorem part_llrlrrrllrlrrlrrrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.r (by decide +kernel) part_llrlrrrllrlrrlrrrlrl part_llrlrrrllrlrrlrrrlrr

theorem part_llrlrrrllrlrrlrrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.l (by decide +kernel) part_llrlrrrllrlrrlrrrll part_llrlrrrllrlrrlrrrlr

theorem part_llrlrrrllrlrrlrrrrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.l.ok := by
  apply Work.checked _ 0x72ad39c5a36738cd1b398574e8a6ad64d6c8b9c50d69cad1ad8e8ae9c535b26d172a0
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.l.ok := by
  apply Work.checked _ 0x6b4d5a366ab50d99b360db1c366b46cd5a1ad9b06356a6ab51b32b994d9c578e2c1b358d8d5a9aad5073636c1ad35a355a9ccad435b19ab4d5a830e71b361e4d3c9cc3c9a7670d981b36399cc1b39c3661ccd9a399e631ad0d9b1d334361b32cd9a5a36c6c666cda366330f26ce1b6c70da706cb66d0d6369c366c6d46cd86d8e1ad93a035a6ccad9961b3c98da6acd0366cd86cd83665a6a6d8d8cd3651bc70d8d4d9b1ab46cd87386c6b4d68a1ad39966ca3c99a6b4e4d35a5073700
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrlll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.l.ok := by
  apply Work.checked _ 0x1b4d68da6b42b5365b31b2da6196a356a5ab4d95a1ab58b569b2b419ce26b4d8b715b29ad0d726c5d3a2b9ad14d68339b610d9a6d15a9b369c36ce0cce51acd8d64f1c3365365b26c6cb69b44da1ad363996cd89ad073871cda2838
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrllrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.l.ok := by
  apply Work.checked _ 0x1ad359ac35b1acd60
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrllrrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.l.ok := by
  apply Work.checked _ 0x1b36368d9b0e9369c369ad1ad8763874e0d9b16cd626cb66c46d386b4d69ad0d9b360e93a703696cda1b2c6cdc35b0732d93635a4d9b31ad8366b46b606b64d5a359b2d9b10d69ad1b35a0dcd86b0d9c5d8e26cb6c7119acd8e4d9b61b8636731b3635b0c26ad4d5a8cd96cc9b336c6c6186cd6a365b00
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrllrrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.r.ok := by
  apply Work.checked _ 0x1ad368b5b4e26d918d9b16b536c8c396c6b60d66b4738b64db1c5b886cd8d5a6ad41d3a1b835a6ad1ae4d5a1b362d69ab41ad3586b4d68da717389b2e784366c732d4d972839c370365acd8d272d9cc46b2d6b1366c5b366c21ad94d6cc8da6cb6c41ad35a356a6ab50d9ad35a06cdb0dc33726d1366c6b61c735a36d08cdb19cc6c5b2cd629ab6639c2d9a6b4d9850d9c66ce26d8db0cdb1b6119ab4b554e66c7316b636366c320dad1b356a06cd8b3696cd88d99b98d8b566ad40d6c9b2e46b4cdb16d3620d69ad1ab5356a1b35a6b40d5ad1b16cd8d9b0a732d5b3451d362d5b314d9b17286b4da3366c6d84d99b3635b08b56b1b6385ccd8dc738326cdc2d5b31906cd68d9ab500
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrllrr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.r (by decide +kernel) part_llrlrrrllrlrrlrrrrlrlrllrrl part_llrlrrrllrlrrlrrrrlrlrllrrr

theorem part_llrlrrrllrlrrlrrrrlrlrllr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.r (by decide +kernel) part_llrlrrrllrlrrlrrrrlrlrllrl part_llrlrrrllrlrrlrrrrlrlrllrr

theorem part_llrlrrrllrlrrlrrrrlrlrll : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.l (by decide +kernel) part_llrlrrrllrlrrlrrrrlrlrlll part_llrlrrrllrlrrlrrrrlrlrllr

theorem part_llrlrrrllrlrrlrrrrlrlrlr : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.r.ok := by
  apply Work.checked _ 0x1b66c6d836c6d83763c1c35a6d1ad46cd686ce1acd86cd8d5a366b0db1d8360f31b3cc70763741b4d69b0d9b0758e71b0ec76383a6d06d3598cd9b43666cd8369b1ad4d686cd9b40d699b26c6cd686cd8e66c1b8dad00f631cc7b1361ab9398d5d8e1cc1dc6c366c3b6361b360ee386d8d8766cd86ce60e6c6d8035a6ad46cd9b03569ad35a2b51b66c36c2d9356d361ab66c19b886b4d56a399a7a70cd070
  decide +kernel

theorem part_llrlrrrllrlrrlrrrrlrlrl : start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l.ok :=
  Work.join start.l.l.r.l.r.r.r.l.l.r.l.r.r.l.r.r.r.r.l.r.l.r.l (by decide +kernel) part_llrlrrrllrlrrlrrrrlrlrll part_llrlrrrllrlrrlrrrrlrlrlr
