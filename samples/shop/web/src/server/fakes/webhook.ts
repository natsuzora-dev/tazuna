import { sign, signatureHeader, type WebhookEvent, webhookPath } from "../payments/index.ts";

export async function postWebhook(
  app: { request(path: string, init: RequestInit): Response | Promise<Response> },
  event: WebhookEvent,
  secret: string,
): Promise<Response> {
  const body = JSON.stringify(event);
  return app.request(`/api/payments${webhookPath}`, {
    method: "POST",
    headers: { "content-type": "application/json", [signatureHeader]: sign(body, secret) },
    body,
  });
}
